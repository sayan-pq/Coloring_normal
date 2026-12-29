import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Real
set_option maxHeartbeats 1000000

/-!
# Main statements of Das, Himwich and Mani, arXiv:2205.04285v2

The graph counts take unions of actual copies in the host, so different
witnesses for the same union contribute only once to each count.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace MonochromaticSubgraphs

noncomputable section

/-- A subgraph in a fixed host vertex set. Both orientations encode each edge.
Only images of copies and unions of those images are used in the counts. -/
abbrev Copy (n : ℕ) := Finset (Fin n) × Finset (Fin n × Fin n)

/-- The vertices and edges in the image of a labeling of the pattern. -/
def imageCopy {r n : ℕ} (H : SimpleGraph (Fin r)) (f : Fin r → Fin n) : Copy n := by
  classical
  exact (Finset.univ.image f,
    ((Finset.univ : Finset (Fin r × Fin r)).filter
      (fun e => H.Adj e.1 e.2)).image (fun e => (f e.1, f e.2)))

/-- Edge-preserving injective images, with duplicates removed by `Finset.image`.
Extra host edges between image vertices are permitted. -/
def copies {r n : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    Finset (Copy n) := by
  classical
  exact ((Finset.univ : Finset (Fin r → Fin n)).filter
    (fun f => Function.Injective f ∧ ∀ u v, H.Adj u v → G.Adj (f u) (f v))).image
    (imageCopy H)

/-- Equation (1.1), using actual copies in place of dividing by automorphisms. -/
def monochromaticCount {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) : ℝ := by
  classical
  exact ↑((copies H G).filter (fun F =>
    ∀ u ∈ F.1, ∀ v ∈ F.1, χ u = χ v)).card

/-- Uniform average over all colorings, representing independent uniform vertex colors. -/
def colorAverage {n c : ℕ} (f : (Fin n → Fin c) → ℝ) : ℝ :=
  (∑ χ, f χ) / (c : ℝ) ^ n

def countVariance {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  colorAverage fun χ : Fin n → Fin c =>
    (monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G)) ^ 2

/-- Equation (1.4). Each main theorem assumes at least one copy of the pattern. -/
def normalizedCount {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  (monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G)) /
    Real.sqrt (countVariance c H G)

def absoluteMoment {r n : ℕ} (c m : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  colorAverage fun χ => |normalizedCount c H G χ| ^ m

def fourthMoment {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  colorAverage fun χ => normalizedCount c H G χ ^ 4

def normalizedCDF {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (x : ℝ) : ℝ := by
  classical
  exact colorAverage fun χ => if normalizedCount c H G χ ≤ x then 1 else 0

def normalCDF (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)

def kolmogorovDistance {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ⨆ x : ℝ, |normalizedCDF c H G x - normalCDF x|

/-- Convergence in distribution expressed using CDF convergence at every real
point, since the standard normal CDF is continuous everywhere. -/
def TendsToStandardNormal {r : ℕ} {n : ℕ → ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : (i : ℕ) → SimpleGraph (Fin (n i))) : Prop :=
  ∀ x : ℝ, Tendsto (fun i => normalizedCDF c H (G i) x) atTop (𝓝 (normalCDF x))

/-- Definition 1.1, realized in a fixed host. -/
def join {n k : ℕ} (F : Fin k → Copy n) : Copy n :=
  (Finset.univ.biUnion (fun i => (F i).1), Finset.univ.biUnion (fun i => (F i).2))

/-- Conditions (1.2) and (1.3) for a witnessing tuple in Definition 1.2. -/
def IsGoodTuple {n : ℕ} (r : ℕ) (F : Fin 4 → Copy n) : Prop :=
  (∀ i : Fin 4, (join F).1.card -
    ((Finset.univ.erase i).biUnion (fun j => (F j).1)).card ≤ r - 2) ∧
  (∀ π : Equiv.Perm (Fin 4), (join F).1.card ≤
    ((F (π 0)).1 ∪ (F (π 1)).1).card +
    ((F (π 2)).1 ∪ (F (π 3)).1).card - 2)

/-- Definition 1.3. The two common vertices are distinct. -/
def IsTwoSharedTuple {n k : ℕ} (F : Fin k → Copy n) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∀ i, u ∈ (F i).1 ∧ v ∈ (F i).1

private def repeatCopyIndex (i : Fin 4) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem repeatCopyIndex_surjective : Function.Surjective repeatCopyIndex := by
  change ∀ j : Fin 2, ∃ i : Fin 4, repeatCopyIndex i = j
  decide

private theorem repeatCopyIndex_has_partner :
    ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ repeatCopyIndex j = repeatCopyIndex i := by decide

private theorem join_repeatCopies {n : ℕ} (F : Fin 2 → Copy n) :
    join (fun i : Fin 4 => F (repeatCopyIndex i)) = join F := by
  classical
  apply Prod.ext
  · ext v
    simp only [join, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨repeatCopyIndex i, hi⟩, fun ⟨i, hi⟩ => by
      obtain ⟨j, rfl⟩ := repeatCopyIndex_surjective i
      exact ⟨j, hi⟩⟩
  · ext e
    simp only [join, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨repeatCopyIndex i, hi⟩, fun ⟨i, hi⟩ => by
      obtain ⟨j, rfl⟩ := repeatCopyIndex_surjective i
      exact ⟨j, hi⟩⟩

/-- Repeating both copies of a two-shared pair gives a good quadruple with
exactly the same vertices and edges. -/
private theorem goodTuple_of_twoShared {n r : ℕ} {F : Fin 2 → Copy n}
    (h : IsTwoSharedTuple F) :
    IsGoodTuple r (fun i : Fin 4 => F (repeatCopyIndex i)) := by
  classical
  let D : Fin 4 → Copy n := fun i => F (repeatCopyIndex i)
  change IsGoodTuple r D
  constructor
  · intro i
    have hsub : (join D).1 ⊆ (Finset.univ.erase i).biUnion (fun j => (D j).1) := by
      intro v hv
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
      by_cases hj : j = i
      · subst j
        obtain ⟨k, hk, hki⟩ := repeatCopyIndex_has_partner i
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩,
          by simpa only [D, hki] using hvj⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hvj⟩
    rw [Nat.sub_eq_zero_of_le (Finset.card_le_card hsub)]
    exact Nat.zero_le _
  · intro π
    let L := (D (π 0)).1 ∪ (D (π 1)).1
    let R := (D (π 2)).1 ∪ (D (π 3)).1
    change (join D).1.card ≤ L.card + R.card - 2
    have hsub : (join D).1 ⊆ L ∪ R := by
      intro v hv
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨k, rfl⟩ := π.surjective j
      have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases hcases k with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvj)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvj)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hvj)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hvj)
    obtain ⟨u, v, huv, hshared⟩ := h
    have hpair : ({u, v} : Finset (Fin n)) ⊆ L ∩ R := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (hshared _).1, Finset.mem_union_left _ (hshared _).1⟩
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (hshared _).2, Finset.mem_union_left _ (hshared _).2⟩
    have hinter : 2 ≤ (L ∩ R).card := by simpa [huv] using Finset.card_le_card hpair
    have hunion := Finset.card_union_add_card_inter L R
    have hle := Finset.card_le_card hsub
    omega

private theorem join_vertices_eq_pairUnions {n : ℕ} (F : Fin 4 → Copy n)
    (π : Equiv.Perm (Fin 4)) :
    (join F).1 = ((F (π 0)).1 ∪ (F (π 1)).1) ∪
      ((F (π 2)).1 ∪ (F (π 3)).1) := by
  classical
  ext v
  simp only [join, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := π.surjective i
    rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with
      rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro ((h | h) | (h | h))
    · exact ⟨π 0, h⟩
    · exact ⟨π 1, h⟩
    · exact ⟨π 2, h⟩
    · exact ⟨π 3, h⟩

private theorem goodTuple_pairUnion_inter_ge_two {n r : ℕ} {F : Fin 4 → Copy n}
    (h : IsGoodTuple r F) (hF : (join F).1.Nonempty) (π : Equiv.Perm (Fin 4)) :
    2 ≤ (((F (π 0)).1 ∪ (F (π 1)).1) ∩ ((F (π 2)).1 ∪ (F (π 3)).1)).card := by
  let L := (F (π 0)).1 ∪ (F (π 1)).1
  let R := (F (π 2)).1 ∪ (F (π 3)).1
  change 2 ≤ (L ∩ R).card
  have hg : (join F).1.card ≤ L.card + R.card - 2 := h.2 π
  rw [join_vertices_eq_pairUnions F π] at hg
  change (L ∪ R).card ≤ L.card + R.card - 2 at hg
  have hcard := Finset.card_union_add_card_inter L R
  have hn : 0 < (L ∪ R).card := by
    apply Finset.card_pos.mpr
    simpa only [join_vertices_eq_pairUnions F π] using hF
  omega

private theorem join_vertices_eq_otherUnion {n : ℕ} (F : Fin 4 → Copy n) (i : Fin 4) :
    (join F).1 = (F i).1 ∪ ((Finset.univ.erase i).biUnion (fun j => (F j).1)) := by
  classical
  ext v
  simp only [join, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr ⟨j, ⟨hji, hj⟩⟩
  · rintro (hi | ⟨j, _, hj⟩)
    · exact ⟨i, hi⟩
    · exact ⟨j, hj⟩

/-- Condition (1.2) is equivalent to the copy sharing at least two vertices
with the union of the remaining copies, for a copy of size at least two. -/
private theorem goodTuple_copyOverlap_iff {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (i : Fin 4) (hcard : (F i).1.card = r) :
    (join F).1.card - ((Finset.univ.erase i).biUnion (fun j => (F j).1)).card ≤ r - 2 ↔
      2 ≤ ((F i).1 ∩ ((Finset.univ.erase i).biUnion (fun j => (F j).1))).card := by
  let B := (Finset.univ.erase i).biUnion (fun j => (F j).1)
  rw [join_vertices_eq_otherUnion F i]
  change ((F i).1 ∪ B).card - B.card ≤ r - 2 ↔ 2 ≤ ((F i).1 ∩ B).card
  have h := Finset.card_union_add_card_inter (F i).1 B
  omega

private theorem four_indices_pair_partition :
    ∀ a b d e : Fin 4, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      (({a, b} : Finset (Fin 4)) = {0, 1} ∧ ({d, e} : Finset (Fin 4)) = {2, 3}) ∨
      (({a, b} : Finset (Fin 4)) = {2, 3} ∧ ({d, e} : Finset (Fin 4)) = {0, 1}) ∨
      (0 ∈ ({a, b} : Finset (Fin 4)) ∧ 1 ∈ ({d, e} : Finset (Fin 4))) ∨
      (1 ∈ ({a, b} : Finset (Fin 4)) ∧ 0 ∈ ({d, e} : Finset (Fin 4))) := by
  decide

/-- If both original pairs and their two unions share at least two vertices,
the resulting quadruple satisfies both good-join conditions. -/
private theorem goodTuple_of_overlapping_pairs {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r)
    (h01 : 2 ≤ ((F 0).1 ∩ (F 1).1).card)
    (h23 : 2 ≤ ((F 2).1 ∩ (F 3).1).card)
    (hboth : 2 ≤ (((F 0).1 ∪ (F 1).1) ∩ ((F 2).1 ∪ (F 3).1)).card) :
    IsGoodTuple r F := by
  classical
  constructor
  · intro i
    apply (goodTuple_copyOverlap_iff hr F i (hcard i)).2
    have addPartner (i j : Fin 4) (hji : j ≠ i)
        (hj : 2 ≤ ((F i).1 ∩ (F j).1).card) :
        2 ≤ ((F i).1 ∩ (Finset.univ.erase i).biUnion (fun k => (F k).1)).card := by
      refine hj.trans (Finset.card_le_card ?_)
      intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
          (Finset.mem_inter.mp hv).2⟩⟩
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl
    · exact addPartner 0 1 (by decide) h01
    · exact addPartner 1 0 (by decide) (by simpa only [Finset.inter_comm] using h01)
    · exact addPartner 2 3 (by decide) h23
    · exact addPartner 3 2 (by decide) (by simpa only [Finset.inter_comm] using h23)
  · intro π
    let L : Finset (Fin 4) := {π 0, π 1}
    let R : Finset (Fin 4) := {π 2, π 3}
    let U := fun A : Finset (Fin 4) => A.biUnion (fun i => (F i).1)
    have hUL : U L = (F (π 0)).1 ∪ (F (π 1)).1 := by simp [U, L, Finset.biUnion_insert]
    have hUR : U R = (F (π 2)).1 ∪ (F (π 3)).1 := by simp [U, R, Finset.biUnion_insert]
    have hpart : (L = {0, 1} ∧ R = {2, 3}) ∨ (L = {2, 3} ∧ R = {0, 1}) ∨
        (0 ∈ L ∧ 1 ∈ R) ∨ (1 ∈ L ∧ 0 ∈ R) :=
      four_indices_pair_partition (π 0) (π 1) (π 2) (π 3)
        (fun h => (by decide : (0 : Fin 4) ≠ 1) (π.injective h))
        (fun h => (by decide : (0 : Fin 4) ≠ 2) (π.injective h))
        (fun h => (by decide : (0 : Fin 4) ≠ 3) (π.injective h))
        (fun h => (by decide : (1 : Fin 4) ≠ 2) (π.injective h))
        (fun h => (by decide : (1 : Fin 4) ≠ 3) (π.injective h))
        (fun h => (by decide : (2 : Fin 4) ≠ 3) (π.injective h))
    have hoverlap : 2 ≤ (U L ∩ U R).card := by
      rcases hpart with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ | ⟨hl, hr'⟩ | ⟨hl, hr'⟩
      · rw [hl, hr']
        simpa only [U, Finset.biUnion_insert, Finset.singleton_biUnion] using hboth
      · rw [Finset.inter_comm, hl, hr']
        simpa only [U, Finset.biUnion_insert, Finset.singleton_biUnion] using hboth
      · refine h01.trans (Finset.card_le_card ?_)
        intro v hv
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨0, hl, (Finset.mem_inter.mp hv).1⟩,
          Finset.mem_biUnion.mpr ⟨1, hr', (Finset.mem_inter.mp hv).2⟩⟩
      · refine h01.trans (Finset.card_le_card ?_)
        intro v hv
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨1, hl, (Finset.mem_inter.mp hv).2⟩,
          Finset.mem_biUnion.mpr ⟨0, hr', (Finset.mem_inter.mp hv).1⟩⟩
    rw [join_vertices_eq_pairUnions F π, ← hUL, ← hUR]
    have hsum := Finset.card_union_add_card_inter (U L) (U R)
    omega

/-- For a good quadruple, the first copy either has a double overlap with
one of the other copies or the remaining three have a connected overlap
graph. The second case is expressed by its three possible spanning paths. -/
private theorem goodTuple_double_overlap_or_connected_triple {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r)
    (h : IsGoodTuple r F) (π : Equiv.Perm (Fin 4)) :
    (∃ j : Fin 4, j ≠ 0 ∧ 2 ≤ ((F (π 0)).1 ∩ (F (π j)).1).card) ∨
      (((F (π 1)).1 ∩ (F (π 2)).1).Nonempty ∧
        ((F (π 1)).1 ∩ (F (π 3)).1).Nonempty) ∨
      (((F (π 1)).1 ∩ (F (π 2)).1).Nonempty ∧
        ((F (π 2)).1 ∩ (F (π 3)).1).Nonempty) ∨
      (((F (π 1)).1 ∩ (F (π 3)).1).Nonempty ∧
        ((F (π 2)).1 ∩ (F (π 3)).1).Nonempty) := by
  classical
  by_cases hb : ∃ j : Fin 4, j ≠ 0 ∧ 2 ≤ ((F (π 0)).1 ∩ (F (π j)).1).card
  · exact Or.inl hb
  right
  let W : Fin 4 → Finset (Fin n) := fun j => (F (π j)).1
  have no_isolated {j : Fin 4} (hj : j ≠ 0)
      (hisol : ∀ k : Fin 4, k ≠ j → k ≠ 0 → ¬ (W j ∩ W k).Nonempty) : False := by
    have hover := (goodTuple_copyOverlap_iff hr F (π j) (hcard (π j))).1 (h.1 (π j))
    have hsub : ((F (π j)).1 ∩ (Finset.univ.erase (π j)).biUnion (fun k => (F k).1)) ⊆
        W 0 ∩ W j := by
      intro v hv
      obtain ⟨hvj, hvo⟩ := Finset.mem_inter.mp hv
      obtain ⟨k', hk', hvk⟩ := Finset.mem_biUnion.mp hvo
      obtain ⟨k, rfl⟩ := π.surjective k'
      have hkj : k ≠ j := fun he => (Finset.mem_erase.mp hk').1 (congrArg π he)
      by_cases hk : k = 0
      · subst k
        exact Finset.mem_inter.mpr ⟨hvk, hvj⟩
      · exact (hisol k hkj hk ⟨v, Finset.mem_inter.mpr ⟨hvj, hvk⟩⟩).elim
    exact hb ⟨j, hj, hover.trans (Finset.card_le_card hsub)⟩
  have hcases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h1 : (W 1 ∩ W 2).Nonempty ∨ (W 1 ∩ W 3).Nonempty := by
    by_contra! h1
    apply no_isolated (j := 1) (by decide)
    intro k hk hk0
    rcases hcases k with rfl | rfl | rfl | rfl
    · exact (hk0 rfl).elim
    · exact (hk rfl).elim
    · exact h1.1
    · exact h1.2
  have h2 : (W 1 ∩ W 2).Nonempty ∨ (W 2 ∩ W 3).Nonempty := by
    by_contra! h2
    apply no_isolated (j := 2) (by decide)
    intro k hk hk0
    rcases hcases k with rfl | rfl | rfl | rfl
    · exact (hk0 rfl).elim
    · simpa only [Finset.inter_comm] using h2.1
    · exact (hk rfl).elim
    · exact h2.2
  have h3 : (W 1 ∩ W 3).Nonempty ∨ (W 2 ∩ W 3).Nonempty := by
    by_contra! h3
    apply no_isolated (j := 3) (by decide)
    intro k hk hk0
    rcases hcases k with rfl | rfl | rfl | rfl
    · exact (hk0 rfl).elim
    · simpa only [Finset.inter_comm] using h3.1
    · simpa only [Finset.inter_comm] using h3.2
    · exact (hk rfl).elim
  change ((W 1 ∩ W 2).Nonempty ∧ (W 1 ∩ W 3).Nonempty) ∨
    ((W 1 ∩ W 2).Nonempty ∧ (W 2 ∩ W 3).Nonempty) ∨
    ((W 1 ∩ W 3).Nonempty ∧ (W 2 ∩ W 3).Nonempty)
  rcases h1 with h12 | h13
  · rcases h3 with h13 | h23
    · exact Or.inl ⟨h12, h13⟩
    · exact Or.inr (Or.inl ⟨h12, h23⟩)
  · rcases h2 with h12 | h23
    · exact Or.inl ⟨h12, h13⟩
    · exact Or.inr (Or.inr ⟨h13, h23⟩)

/-- Enumerate all qualifying unions, allowing repeated constituent copies. -/
def joinCopies {r n k : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (P : (Fin k → Copy n) → Prop) : Finset (Copy n) := by
  classical
  exact ((Finset.univ : Finset (Fin k → Copy n)).filter
    (fun F => (∀ i, F i ∈ copies H G) ∧ P F)).image join

def goodJoinCount {r n : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) : ℝ :=
  (joinCopies H G (IsGoodTuple r)).card

def twoSharedJoinCount {r n : ℕ} (k : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  (joinCopies H G (IsTwoSharedTuple (k := k))).card

private theorem twoSharedJoinCopies_subset_good {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) :
    joinCopies H G (IsTwoSharedTuple (k := 2)) ⊆ joinCopies H G (IsGoodTuple r) := by
  classical
  intro Q hQ
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
  have hf := (Finset.mem_filter.mp hF).2
  exact Finset.mem_image.mpr
    ⟨(fun i : Fin 4 => F (repeatCopyIndex i)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i => hf.1 (repeatCopyIndex i), goodTuple_of_twoShared hf.2⟩⟩,
      join_repeatCopies F⟩

private theorem copy_has_two_vertices {r n : ℕ} (hr : 2 ≤ r)
    {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin n)} {F : Copy n}
    (hF : F ∈ copies H G) :
    ∃ u ∈ F.1, ∃ v ∈ F.1, u ≠ v := by
  classical
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
  have hinj := (Finset.mem_filter.mp hf).2.1
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  exact ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
    f b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩,
    fun h => hab (hinj h)⟩

/-- A single copy witnesses a 2-shared 2-join by repeating that copy. -/
theorem twoSharedJoinCount_pos {r n : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) : 0 < twoSharedJoinCount 2 H G := by
  classical
  obtain ⟨F, hF⟩ := hCopies
  obtain ⟨u, hu, v, hv, huv⟩ := copy_has_two_vertices hr hF
  let family : Fin 2 → Copy n := fun _ => F
  have hfamily : (∀ i, family i ∈ copies H G) ∧ IsTwoSharedTuple family :=
    ⟨fun _ => hF, ⟨u, v, huv, fun _ => ⟨hu, hv⟩⟩⟩
  have hmem : join family ∈ joinCopies H G (IsTwoSharedTuple (k := 2)) := by
    exact Finset.mem_image.mpr
      ⟨family, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfamily⟩, rfl⟩
  unfold twoSharedJoinCount
  exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩

/-- With at least one copy and two available colors, the count takes two values. -/
private theorem monochromaticCount_varies {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    ∃ χ ψ : Fin n → Fin c, monochromaticCount H G χ < monochromaticCount H G ψ := by
  classical
  obtain ⟨F, hF⟩ := hCopies
  obtain ⟨u, hu, v, hv, huv⟩ := copy_has_two_vertices hr hF
  let a : Fin c := ⟨0, by omega⟩
  let b : Fin c := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  let χ : Fin n → Fin c := fun w => if w = u then a else b
  refine ⟨χ, fun _ => a, ?_⟩
  unfold monochromaticCount
  have hall : (copies H G).filter (fun J =>
      ∀ x ∈ J.1, ∀ y ∈ J.1, (fun _ : Fin n => a) x = (fun _ : Fin n => a) y) =
      copies H G := by simp
  rw [hall]
  have hsubset : (copies H G).filter (fun J =>
      ∀ x ∈ J.1, ∀ y ∈ J.1, χ x = χ y) ⊂ copies H G := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hm : F ∈ (copies H G).filter (fun J =>
        ∀ x ∈ J.1, ∀ y ∈ J.1, χ x = χ y) := heq.symm ▸ hF
    have hmono := (Finset.mem_filter.mp hm).2 u hu v hv
    exact hab (by simpa [χ, huv.symm] using hmono)
  exact_mod_cast Finset.card_lt_card hsubset

/-- The positive square root used in (1.4) is defined for every admissible host. -/
theorem countVariance_pos {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) : 0 < countVariance c H G := by
  obtain ⟨χ, ψ, hlt⟩ := monochromaticCount_varies hr hc H G hCopies
  let μ := colorAverage (monochromaticCount (c := c) H G)
  have hne : ∃ ξ : Fin n → Fin c, monochromaticCount H G ξ ≠ μ := by
    by_cases hχ : monochromaticCount H G χ = μ
    · exact ⟨ψ, fun hψ => (ne_of_lt hlt) (hχ.trans hψ.symm)⟩
    · exact ⟨χ, hχ⟩
  obtain ⟨ξ, hξ⟩ := hne
  change 0 < (∑ ω : Fin n → Fin c, (monochromaticCount H G ω - μ) ^ 2) /
    (c : ℝ) ^ n
  apply div_pos _ (pow_pos (by exact_mod_cast (show 0 < c by omega)) _)
  calc
    0 < (monochromaticCount H G ξ - μ) ^ 2 := by
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hξ)
    _ ≤ ∑ ω : Fin n → Fin c, (monochromaticCount H G ω - μ) ^ 2 :=
      Finset.single_le_sum (fun ω _ => sq_nonneg (monochromaticCount H G ω - μ))
        (Finset.mem_univ ξ)

/-- The normalized count has second moment one on every admissible host. -/
theorem normalizedCount_secondMoment {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    colorAverage (fun χ => normalizedCount c H G χ ^ 2) = 1 := by
  classical
  have hv := countVariance_pos hr hc H G hCopies
  calc
    colorAverage (fun χ => normalizedCount c H G χ ^ 2) =
        countVariance c H G / Real.sqrt (countVariance c H G) ^ 2 := by
      let f := fun χ : Fin n → Fin c =>
        (monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G)) ^ 2
      let d := Real.sqrt (countVariance c H G) ^ 2
      simp only [normalizedCount, div_pow, colorAverage]
      change (∑ χ, f χ / d) / (c : ℝ) ^ n = ((∑ χ, f χ) / (c : ℝ) ^ n) / d
      rw [← Finset.sum_div, div_right_comm]
    _ = 1 := by rw [Real.sq_sqrt hv.le, div_self hv.ne']

/-- The normalized count has mean zero on a nonempty palette. -/
theorem normalizedCount_mean {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    colorAverage (normalizedCount c H G) = 0 := by
  classical
  let f : (Fin n → Fin c) → ℝ := monochromaticCount H G
  let N : ℝ := (c : ℝ) ^ n
  have hN : N ≠ 0 := ne_of_gt (pow_pos (by exact_mod_cast hc) _)
  have hcard : (Fintype.card (Fin n → Fin c) : ℝ) = N := by
    simp [N, Fintype.card_fun]
  have hsum : (∑ χ, (f χ - (∑ ω, f ω) / N)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hcard]
    field_simp [hN]
    <;> ring
  change (∑ χ, (f χ - (∑ ω, f ω) / N) /
    Real.sqrt (countVariance c H G)) / N = 0
  have hfactor : (∑ χ, (f χ - (∑ ω, f ω) / N) /
      Real.sqrt (countVariance c H G)) =
      (∑ χ, (f χ - (∑ ω, f ω) / N)) /
        Real.sqrt (countVariance c H G) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hfactor, hsum, zero_div, zero_div]

/-- The centered indicator of a coloring taking a specified color. -/
private def centeredColor {c : ℕ} (actual target : Fin c) : ℝ :=
  (if actual = target then 1 else 0) - 1 / (c : ℝ)

private theorem sum_centeredColor {c : ℕ} (b : Fin c) :
    ∑ a : Fin c, centeredColor a b = 0 := by
  classical
  have hc : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Nat.zero_lt_of_lt b.isLt))
  simp only [centeredColor, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  rw [show (∑ a : Fin c, if a = b then (1 : ℝ) else 0) = 1 by
    simp [Finset.sum_ite_eq']]
  field_simp [hc]

/-- The factor in the paper's Hoeffding expansion indexed by a vertex subset. -/
private def colorKernel {n c : ℕ} (S : Finset (Fin n)) (b : Fin c)
    (χ : Fin n → Fin c) : ℝ :=
  ∏ v ∈ S, centeredColor (χ v) b

private theorem colorKernel_eq_of_eqOn {n c : ℕ} {S : Finset (Fin n)} {b : Fin c}
    {χ ψ : Fin n → Fin c} (h : ∀ v ∈ S, χ v = ψ v) :
    colorKernel S b χ = colorKernel S b ψ := by
  unfold colorKernel
  exact Finset.prod_congr rfl (fun v hv => by rw [h v hv])

/-- Summing over a vertex in the kernel's support cancels the kernel with all
other vertex colors fixed. This is the coordinate calculation of Lemma 2.4. -/
private theorem sum_update_colorKernel {n c : ℕ} {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (b : Fin c) (χ : Fin n → Fin c) :
    ∑ a : Fin c, colorKernel S b (Function.update χ v a) = 0 := by
  classical
  have hfactor (a : Fin c) :
      colorKernel S b (Function.update χ v a) =
        colorKernel (S.erase v) b χ * centeredColor a b := by
    unfold colorKernel
    rw [← Finset.prod_erase_mul S _ hv, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun w hw =>
      congrArg (fun d => centeredColor d b)
        (Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _)
  simp only [hfactor, ← Finset.mul_sum, sum_centeredColor, mul_zero]

/-- A function with zero sum over one coordinate is orthogonal to every
function that ignores that coordinate. -/
private theorem colorAverage_mul_eq_zero_of_sum_update {n c : ℕ} {v : Fin n}
    (a₀ : Fin c) (f g : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ ψ, (∀ w : Fin n, w ≠ v → χ w = ψ w) → f χ = f ψ)
    (hg : ∀ χ, ∑ a : Fin c, g (Function.update χ v a) = 0) :
    colorAverage (fun χ => f χ * g χ) = 0 := by
  classical
  let e := Equiv.funSplitAt v (Fin c)
  let integrand : (Fin c × ({w : Fin n // w ≠ v} → Fin c)) → ℝ :=
    fun p => f (e.symm p) * g (e.symm p)
  unfold colorAverage
  rw [Fintype.sum_equiv e _ integrand (fun χ => by simp [integrand]),
    Fintype.sum_prod_type_right]
  suffices h : ∀ ξ : {w : Fin n // w ≠ v} → Fin c, ∑ a, integrand (a, ξ) = 0 by
    simp [h]
  intro ξ
  let χ₀ := e.symm (a₀, ξ)
  have hupdate (a : Fin c) : e.symm (a, ξ) = Function.update χ₀ v a := by
    funext w
    by_cases hw : w = v
    · subst w
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [χ₀, e, Equiv.funSplitAt, Equiv.piSplitAt, hw]
  have hkeep (a : Fin c) : f (e.symm (a, ξ)) = f χ₀ := by
    rw [hupdate]
    exact hf _ _ (fun _ hw => Function.update_of_ne hw _ _)
  simp only [integrand, hkeep]
  simp only [hupdate, ← Finset.mul_sum, hg, mul_zero]

/-- A centered coordinate cancels even with an extra factor depending on the
other vertex colors. This is the cancellation used for products of kernels. -/
private theorem colorAverage_mul_kernel_eq_zero {n c : ℕ} {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (b : Fin c) (f : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ ψ, (∀ w : Fin n, w ≠ v → χ w = ψ w) → f χ = f ψ) :
    colorAverage (fun χ => f χ * colorKernel S b χ) = 0 :=
  colorAverage_mul_eq_zero_of_sum_update b f _ hf (sum_update_colorKernel hv b)

/-- Expand the product of the raw indicators into centered kernels indexed by
subsets of the copy, as in the calculation underlying Lemma 2.5. -/
private theorem colorIndicator_expand {n c : ℕ} (S : Finset (Fin n)) (b : Fin c)
    (χ : Fin n → Fin c) :
    (∏ v ∈ S, if χ v = b then (1 : ℝ) else 0) =
      ∑ W ∈ S.powerset, colorKernel W b χ * (1 / (c : ℝ)) ^ (S.card - W.card) := by
  classical
  have hsum (v : Fin n) :
      centeredColor (χ v) b + 1 / (c : ℝ) = (if χ v = b then 1 else 0) := by
    unfold centeredColor
    ring
  simp_rw [← hsum]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro W hW
  simp [colorKernel, Finset.card_sdiff (Finset.mem_powerset.mp hW)]

private theorem prod_color_indicator {n c : ℕ} (S : Finset (Fin n))
    (b : Fin c) (χ : Fin n → Fin c) :
    (∏ v ∈ S, if χ v = b then (1 : ℝ) else 0) =
      if ∀ v ∈ S, χ v = b then 1 else 0 := by
  classical
  split_ifs with hb
  · exact Finset.prod_eq_one fun v hv => if_pos (hb v hv)
  · push_neg at hb
    obtain ⟨v, hv, hne⟩ := hb
    exact Finset.prod_eq_zero hv (if_neg hne)

/-- For a nonempty vertex set the monochromatic event is the sum of the
disjoint events that every vertex has a specified color. -/
private theorem monoIndicator_eq_sum {n c : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (χ : Fin n → Fin c) :
    (if ∀ u ∈ S, ∀ v ∈ S, χ u = χ v then (1 : ℝ) else 0) =
      ∑ b : Fin c, ∏ v ∈ S, if χ v = b then (1 : ℝ) else 0 := by
  classical
  obtain ⟨u, hu⟩ := hS
  simp_rw [prod_color_indicator]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (χ u) (Finset.mem_univ _) (fun b _ hb => by
      exact if_neg (fun hall => hb (hall u hu).symm))]
    exact (if_pos (fun v hv => h v hv u hu)).symm
  · symm
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg fun hall => h (fun x hx y hy => (hall x hx).trans (hall y hy).symm)

/-- The order-one terms cancel on summing over the target color. -/
private theorem sum_colorKernel_singleton {n c : ℕ} (v : Fin n)
    (χ : Fin n → Fin c) : ∑ b : Fin c, colorKernel {v} b χ = 0 := by
  classical
  simpa only [colorKernel, Finset.prod_singleton, centeredColor, eq_comm] using
    sum_centeredColor (χ v)

/-- The full monochromatic indicator expands over subsets of the vertex set.
The empty subset contributes its mean and singleton subsets cancel. -/
private theorem monoIndicator_expand {n c : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (χ : Fin n → Fin c) :
    (if ∀ u ∈ S, ∀ v ∈ S, χ u = χ v then (1 : ℝ) else 0) =
      ∑ W ∈ S.powerset,
        (∑ b : Fin c, colorKernel W b χ) * (1 / (c : ℝ)) ^ (S.card - W.card) := by
  classical
  simp only [monoIndicator_eq_sum hS, colorIndicator_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.sum_mul]

private theorem colorAverage_kernel_nonempty {n c : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (b : Fin c) :
    colorAverage (colorKernel S b) = 0 := by
  obtain ⟨v, hv⟩ := hS
  simpa only [one_mul] using
    colorAverage_mul_kernel_eq_zero hv b (fun _ => 1) (fun _ _ _ => rfl)

private theorem colorAverage_sum {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => ∑ j ∈ s, f j χ) = ∑ j ∈ s, colorAverage (f j) := by
  unfold colorAverage
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The fourth moment of a finite sum expands over ordered quadruples. -/
private theorem colorAverage_sum_fourth {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => (∑ i ∈ s, f i χ) ^ 4) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
        colorAverage (fun χ => f i χ * (f j χ * (f k χ * f l χ))) := by
  have expand (χ : Fin n → Fin c) :
      (∑ i ∈ s, f i χ) ^ 4 =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
          f i χ * (f j χ * (f k χ * f l χ)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [expand, colorAverage_sum]

/-- Zero terms can be removed before taking the fourth moment. -/
private theorem colorAverage_sum_fourth_filter {n c : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → (Fin n → Fin c) → ℝ)
    (d : ℝ) :
    colorAverage (fun χ => ((∑ i ∈ s, if p i then f i χ else 0) / d) ^ 4) =
      ∑ i ∈ s.filter p, ∑ j ∈ s.filter p, ∑ k ∈ s.filter p, ∑ l ∈ s.filter p,
        colorAverage (fun χ => (f i χ / d) *
          ((f j χ / d) * ((f k χ / d) * (f l χ / d)))) := by
  simpa only [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, ite_mul, zero_mul] using
    colorAverage_sum_fourth (s.filter p) (fun i χ => f i χ / d)

private theorem colorAverage_mul_const {n c : ℕ}
    (f : (Fin n → Fin c) → ℝ) (d : ℝ) :
    colorAverage (fun χ => f χ * d) = colorAverage f * d := by
  unfold colorAverage
  rw [← Finset.sum_mul]
  ring

/-- Expectation of a monochromatic indicator, computed by the empty subset term. -/
private theorem colorAverage_monoIndicator {n c : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hc : 0 < c) :
    colorAverage (fun χ : Fin n → Fin c =>
      if ∀ u ∈ S, ∀ v ∈ S, χ u = χ v then (1 : ℝ) else 0) =
      (c : ℝ) * (1 / (c : ℝ)) ^ S.card := by
  classical
  have hcount : (Fintype.card (Fin n → Fin c) : ℝ) = (c : ℝ) ^ n := by
    simp [Fintype.card_fun]
  have hnonzero : (c : ℝ) ^ n ≠ 0 := (pow_pos (by exact_mod_cast hc) _).ne'
  have hone (b : Fin c) : colorAverage (colorKernel (n := n) ∅ b) = 1 := by
    change (∑ χ : Fin n → Fin c, colorKernel ∅ b χ) / (c : ℝ) ^ n = 1
    simp only [colorKernel, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one, hcount, div_self hnonzero]
  simp only [monoIndicator_expand hS, colorAverage_sum, colorAverage_mul_const]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _) (fun W _ hW => by
    have hz : ∑ b : Fin c, colorAverage (colorKernel W b) = 0 :=
      Finset.sum_eq_zero fun b _ =>
        colorAverage_kernel_nonempty (Finset.nonempty_iff_ne_empty.mpr hW) b
    rw [hz, zero_mul])]
  simp [hone]

private theorem copy_card {r n : ℕ}
    {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin n)} {F : Copy n}
    (hF : F ∈ copies H G) : F.1.card = r := by
  classical
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
  have hinj := (Finset.mem_filter.mp hf).2.1
  change (Finset.univ.image f).card = r
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def copyMonoIndicator {n c : ℕ} (F : Copy n) (χ : Fin n → Fin c) : ℝ :=
  if ∀ u ∈ F.1, ∀ v ∈ F.1, χ u = χ v then 1 else 0

private theorem monochromaticCount_eq_sum {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) :
    monochromaticCount H G χ = ∑ F ∈ copies H G, copyMonoIndicator F χ := by
  classical
  unfold monochromaticCount copyMonoIndicator
  rw [← Finset.sum_filter]
  simp

/-- The mean of the monochromatic count is the number of copies times the
probability that the vertices of an individual copy are monochromatic. -/
private theorem monochromaticCount_mean {r n c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    colorAverage (monochromaticCount (c := c) H G) =
      (copies H G).card * ((c : ℝ) * (1 / (c : ℝ)) ^ r) := by
  classical
  rw [show monochromaticCount (c := c) H G = _ from funext (monochromaticCount_eq_sum H G),
    colorAverage_sum]
  calc
    (∑ F ∈ copies H G, colorAverage (copyMonoIndicator (c := c) F)) =
        ∑ _F ∈ copies H G, (c : ℝ) * (1 / (c : ℝ)) ^ r := by
      apply Finset.sum_congr rfl
      intro F hF
      have hcard := copy_card hF
      have hF' : F.1.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hr)
      exact (colorAverage_monoIndicator hF' hc).trans (by rw [hcard])
    _ = _ := by simp

private def copySubsetKernel {n c : ℕ} (S W : Finset (Fin n))
    (χ : Fin n → Fin c) : ℝ :=
  (∑ b : Fin c, colorKernel W b χ) * (1 / (c : ℝ)) ^ (S.card - W.card)

/-- The centered indicator contains only the terms indexed by at least two vertices. -/
private theorem centered_monoIndicator_expand {n c : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (χ : Fin n → Fin c) :
    (if ∀ u ∈ S, ∀ v ∈ S, χ u = χ v then (1 : ℝ) else 0) -
      (c : ℝ) * (1 / (c : ℝ)) ^ S.card =
      ∑ W ∈ S.powerset.filter (fun W => 2 ≤ W.card), copySubsetKernel S W χ := by
  classical
  rw [monoIndicator_expand hS]
  change (∑ W ∈ S.powerset, copySubsetKernel S W χ) -
    (c : ℝ) * (1 / (c : ℝ)) ^ S.card = _
  have hemp : copySubsetKernel S ∅ χ = (c : ℝ) * (1 / (c : ℝ)) ^ S.card := by
    simp [copySubsetKernel, colorKernel]
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset S), hemp, add_sub_cancel_right,
    Finset.sum_filter]
  have hfilter :
      (S.powerset.erase ∅).sum (fun W => copySubsetKernel S W χ) =
      ∑ W ∈ S.powerset, if W ≠ ∅ then copySubsetKernel S W χ else 0 := by
    rw [← Finset.sum_filter, Finset.filter_ne']
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hW : W = ∅
  · subst W
    simp
  · by_cases hcard : 2 ≤ W.card
    · simp [hW, hcard]
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW)
      have h1 : W.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      simp [copySubsetKernel, sum_colorKernel_singleton]

/-- The centered count as a sum of subset kernels over all copies, before
grouping equal vertex subsets or grouping by the last revealed vertex. -/
private theorem centered_count_expand {r n c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) :
    monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G) =
      ∑ F ∈ copies H G, ∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card),
        copySubsetKernel F.1 W χ := by
  classical
  rw [monochromaticCount_eq_sum, monochromaticCount_mean hr hc]
  rw [← show (∑ _F ∈ copies H G, (c : ℝ) * (1 / (c : ℝ)) ^ r) =
    (copies H G).card * ((c : ℝ) * (1 / (c : ℝ)) ^ r) by simp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have hcard := copy_card hF
  have hF' : F.1.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hr)
  simpa only [copyMonoIndicator, hcard] using centered_monoIndicator_expand hF' χ

/-- The increment at a vertex consists of the terms whose support has that
vertex as its maximum. The vertex order is the order on `Fin n`. -/
private def vertexIncrement {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (v : Fin n) (χ : Fin n → Fin c) : ℝ :=
  (∑ F ∈ copies H G, ∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card),
    if W.max = (v : WithBot (Fin n)) then copySubsetKernel F.1 W χ else 0) /
      Real.sqrt (countVariance c H G)

/-- The first assertion of Proposition 2.3 in the finite-coloring model:
the normalized count is the sum of the vertex increments. -/
private theorem normalizedCount_eq_sum_vertexIncrement {r n c : ℕ}
    (hr : 0 < r) (hc : 0 < c) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) :
    normalizedCount c H G χ = ∑ v : Fin n, vertexIncrement H G v χ := by
  classical
  unfold normalizedCount vertexIncrement
  rw [centered_count_expand hr hc, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  have hw : W.Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (by norm_num) (Finset.mem_filter.mp hW).2)
  obtain ⟨v, hv⟩ := Finset.max_of_nonempty hw
  rw [hv]
  simp

/-- Every increment depends only on the colors already revealed, including
the color of its indexing vertex. -/
private theorem vertexIncrement_eq_of_prefix {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (v : Fin n) {χ ψ : Fin n → Fin c}
    (h : ∀ w ≤ v, χ w = ψ w) :
    vertexIncrement H G v χ = vertexIncrement H G v ψ := by
  classical
  unfold vertexIncrement
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro W _
  split_ifs with hw
  · unfold copySubsetKernel
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact colorKernel_eq_of_eqOn (fun w hmem => h w (Finset.le_max_of_eq hmem hw))
  · rfl

/-- After the earlier colors are fixed, the sum of the increment over the
next color is zero. Together with prefix dependence this is the finite
conditional-mean calculation in Proposition 2.3. -/
private theorem sum_update_vertexIncrement {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (v : Fin n) (χ : Fin n → Fin c) :
    ∑ a : Fin c, vertexIncrement H G v (Function.update χ v a) = 0 := by
  classical
  unfold vertexIncrement
  rw [← Finset.sum_div, Finset.sum_comm]
  suffices hzero : (∑ F ∈ copies H G, ∑ a : Fin c,
      ∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card),
        if W.max = (v : WithBot (Fin n)) then
          copySubsetKernel F.1 W (Function.update χ v a) else 0) = 0 by
    rw [hzero, zero_div]
  apply Finset.sum_eq_zero
  intro F _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro W _
  by_cases hw : W.max = (v : WithBot (Fin n))
  · simp only [if_pos hw, copySubsetKernel, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    suffices hz : (∑ b : Fin c, ∑ a : Fin c,
        colorKernel W b (Function.update χ v a)) = 0 by rw [hz, zero_mul]
    simp [sum_update_colorKernel (Finset.mem_of_max hw)]
  · simp [hw]

private theorem copySubsetKernel_eq_of_eqOn {n c : ℕ} {S W : Finset (Fin n)}
    {χ ψ : Fin n → Fin c} (h : ∀ v ∈ W, χ v = ψ v) :
    copySubsetKernel S W χ = copySubsetKernel S W ψ := by
  unfold copySubsetKernel
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => colorKernel_eq_of_eqOn h)

/-- Lemma 3.3(a): the expectation of a product of subset kernels vanishes if
some vertex occurs in exactly one of their supports. -/
private theorem colorAverage_prod_subsetKernel_eq_zero {n c : ℕ} {ι : Type*}
    (I : Finset ι) (S W : ι → Finset (Fin n)) {i : ι} {v : Fin n}
    (hi : i ∈ I) (hv : v ∈ W i)
    (hunique : ∀ j ∈ I, j ≠ i → v ∉ W j) :
    colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, copySubsetKernel (S j) (W j) χ) = 0 := by
  classical
  let f := fun χ : Fin n → Fin c =>
    ∏ j ∈ I.erase i, copySubsetKernel (S j) (W j) χ
  have hf (χ ψ : Fin n → Fin c) (h : ∀ w : Fin n, w ≠ v → χ w = ψ w) :
      f χ = f ψ := by
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hji, hjI⟩ := Finset.mem_erase.mp hj
    exact copySubsetKernel_eq_of_eqOn fun w hw =>
      h w (fun heq => hunique j hjI hji (heq ▸ hw))
  have hprod (χ : Fin n → Fin c) :
      (∏ j ∈ I, copySubsetKernel (S j) (W j) χ) =
      (∑ b : Fin c, f χ * colorKernel (W i) b χ) *
        (1 / (c : ℝ)) ^ ((S i).card - (W i).card) := by
    rw [← Finset.prod_erase_mul _ _ hi, copySubsetKernel, ← mul_assoc, Finset.mul_sum]
  simp only [hprod, colorAverage_mul_const, colorAverage_sum]
  rw [Finset.sum_eq_zero, zero_mul]
  intro b _
  exact colorAverage_mul_kernel_eq_zero hv b f hf

private theorem abs_centeredColor_le_one {c : ℕ} (a b : Fin c) :
    |centeredColor a b| ≤ 1 := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by have := a.isLt; omega)
  have hnonneg : 0 ≤ 1 / (c : ℝ) := by positivity
  have hle : 1 / (c : ℝ) ≤ 1 :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc)).2 (by simpa using hc)
  unfold centeredColor
  rw [abs_le]
  split <;> constructor <;> linarith

private theorem abs_colorKernel_le_one {n c : ℕ} (W : Finset (Fin n)) (b : Fin c)
    (χ : Fin n → Fin c) : |colorKernel W b χ| ≤ 1 := by
  rw [colorKernel, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
    (fun v _ => abs_centeredColor_le_one (χ v) b)

/-- The finite-color factors used in Lemma 3.3(b) have a bound independent of
the host size and the chosen vertex subsets. -/
private theorem abs_copySubsetKernel_le_palette {n c : ℕ} (hc : 0 < c)
    (S W : Finset (Fin n)) (χ : Fin n → Fin c) :
    |copySubsetKernel S W χ| ≤ c := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast (Nat.succ_le_of_lt hc)
  have hdiv : (1 : ℝ) / c ≤ 1 :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc')).2 (by simpa using hc')
  have hpow : (1 / (c : ℝ)) ^ (S.card - W.card) ≤ 1 := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (c : ℝ)) hdiv (S.card - W.card))
  unfold copySubsetKernel
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (c : ℝ)) ^ (S.card - W.card))]
  have hsum : |∑ b : Fin c, colorKernel W b χ| ≤ c := by
    calc
      |∑ b : Fin c, colorKernel W b χ| ≤ ∑ b : Fin c, |colorKernel W b χ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin c, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ => abs_colorKernel_le_one W b χ
      _ = c := by simp
  simpa only [mul_one] using
    (mul_le_mul hsum hpow (by positivity : 0 ≤ (1 / (c : ℝ)) ^ (S.card - W.card))
      (by positivity : 0 ≤ (c : ℝ)))

/-- Coefficient of the kernel supported by a given subset of host vertices.
Each copy containing the subset contributes the same coefficient. -/
private def supportWeight {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : ℝ :=
  ∑ F ∈ copies H G, if W ⊆ F.1 ∧ 2 ≤ W.card
    then (1 / (c : ℝ)) ^ (r - W.card) else 0

private def supportTerm {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  supportWeight c H G W * ∑ b : Fin c, colorKernel W b χ

private theorem centered_count_eq_sum_support {r n c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) :
    monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G) =
      ∑ W : Finset (Fin n), supportTerm H G W χ := by
  classical
  rw [centered_count_expand hr hc]
  let term := fun (F : Copy n) (W : Finset (Fin n)) =>
    if W ⊆ F.1 ∧ 2 ≤ W.card
    then (1 / (c : ℝ)) ^ (r - W.card) * ∑ b : Fin c, colorKernel W b χ
    else 0
  have hFsum (F : Copy n) (hF : F ∈ copies H G) :
      (∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card), copySubsetKernel F.1 W χ) =
        ∑ W : Finset (Fin n), term F W := by
    have hfilter : F.1.powerset.filter (fun W => 2 ≤ W.card) =
        Finset.univ.filter (fun W => W ⊆ F.1 ∧ 2 ≤ W.card) := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
    rw [hfilter, ← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun W _ => by simp [term, copySubsetKernel, copy_card hF, mul_comm])
  calc
    (∑ F ∈ copies H G, ∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card),
      copySubsetKernel F.1 W χ) = ∑ F ∈ copies H G, ∑ W : Finset (Fin n), term F W :=
      Finset.sum_congr rfl hFsum
    _ = ∑ W : Finset (Fin n), ∑ F ∈ copies H G, term F W := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro W _
      unfold supportTerm supportWeight
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F _
      by_cases hj : W ⊆ F.1 ∧ 2 ≤ W.card <;> simp [term, hj]

/-- Group the copy terms in each increment by their distinct supports. -/
private theorem vertexIncrement_eq_sum_support {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (t : Fin n) (χ : Fin n → Fin c) :
    vertexIncrement H G t χ =
      (∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n))), supportTerm H G W χ) /
        Real.sqrt (countVariance c H G) := by
  classical
  let A := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  unfold vertexIncrement
  congr 1
  have hterm (F : Copy n) (hF : F ∈ copies H G) :
      (∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card),
        if W.max = (t : WithBot (Fin n)) then copySubsetKernel F.1 W χ else 0) =
      ∑ W ∈ A, if W ⊆ F.1 then
        (∑ b : Fin c, colorKernel W b χ) * (1 / (c : ℝ)) ^ (r - W.card) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hset : (F.1.powerset.filter (fun W => 2 ≤ W.card)).filter
        (fun W => W.max = (t : WithBot (Fin n))) =
        A.filter (fun W => W ⊆ F.1) := by
      ext W
      simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      tauto
    rw [hset]
    apply Finset.sum_congr rfl
    intro W _
    rw [copySubsetKernel, copy_card hF]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  have hcard := (Finset.mem_filter.mp hW).2.1
  simp only [supportTerm, supportWeight, hcard, and_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : W ⊆ F.1
  · simp only [if_pos h]
    rw [← Finset.sum_mul, mul_comm]
  · simp only [if_neg h, zero_mul]

private theorem supportTerm_eq_of_eqOn {r n c : ℕ} {H : SimpleGraph (Fin r)}
    {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {χ ψ : Fin n → Fin c}
    (h : ∀ v ∈ W, χ v = ψ v) : supportTerm H G W χ = supportTerm H G W ψ := by
  unfold supportTerm
  congr 1
  exact Finset.sum_congr rfl fun _ _ => colorKernel_eq_of_eqOn h

/-- Terms with different supports are orthogonal in the coloring average. -/
private theorem supportTerm_orthogonal {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) {W U : Finset (Fin n)} (hWU : W ≠ U) :
    colorAverage (fun χ : Fin n → Fin c =>
      supportTerm H G W χ * supportTerm H G U χ) = 0 := by
  classical
  have vanish {A B : Finset (Fin n)} {v : Fin n} (hv : v ∈ B) (hnot : v ∉ A) :
      colorAverage (fun χ : Fin n → Fin c =>
        supportTerm H G A χ * supportTerm H G B χ) = 0 := by
    let f := fun χ : Fin n → Fin c => supportTerm H G A χ * supportWeight c H G B
    have h (χ : Fin n → Fin c) :
        supportTerm H G A χ * supportTerm H G B χ =
          ∑ b : Fin c, f χ * colorKernel B b χ := by
      simp [supportTerm, f, mul_assoc, Finset.mul_sum]
    simp only [h, colorAverage_sum]
    apply Finset.sum_eq_zero
    intro b _
    apply colorAverage_mul_kernel_eq_zero hv
    intro χ ψ hχψ
    dsimp [f]
    rw [supportTerm_eq_of_eqOn (fun w hw => hχψ w (by
      intro heq
      exact hnot (heq ▸ hw)))]
  by_cases hsub : W ⊆ U
  · have hrev : ¬ U ⊆ W := fun h => hWU (Finset.Subset.antisymm hsub h)
    rw [Finset.subset_iff] at hrev
    push_neg at hrev
    obtain ⟨v, hv, hnot⟩ := hrev
    exact vanish hv hnot
  · rw [Finset.subset_iff] at hsub
    push_neg at hsub
    obtain ⟨v, hv, hnot⟩ := hsub
    simpa only [mul_comm] using vanish hv hnot

/-- Orthogonality gives the diagonal support expansion of the variance. -/
private theorem countVariance_eq_sum_support {r n c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    countVariance c H G =
      ∑ W : Finset (Fin n), colorAverage (fun χ : Fin n → Fin c => supportTerm H G W χ ^ 2) := by
  classical
  unfold countVariance
  simp only [centered_count_eq_sum_support hr hc, pow_two, Finset.sum_mul,
    Finset.mul_sum, colorAverage_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.sum_eq_single_of_mem W (Finset.mem_univ _) (fun U _ hUW =>
    supportTerm_orthogonal H G hUW)]

/-- The fourth joint cumulant of centered random variables in the coloring
space, expressed as the fourth product moment minus the three pairings. -/
private def fourthJointCumulant {n c : ℕ}
    (f g h k : (Fin n → Fin c) → ℝ) : ℝ :=
  colorAverage (fun χ => f χ * g χ * h χ * k χ) -
    colorAverage (fun χ => f χ * g χ) * colorAverage (fun χ => h χ * k χ) -
    colorAverage (fun χ => f χ * h χ) * colorAverage (fun χ => g χ * k χ) -
    colorAverage (fun χ => f χ * k χ) * colorAverage (fun χ => g χ * h χ)

private theorem fourthJointCumulant_sum₁ {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → Fin c) → ℝ) (g h k : (Fin n → Fin c) → ℝ) :
    fourthJointCumulant (fun χ => ∑ i ∈ s, f i χ) g h k =
      ∑ i ∈ s, fourthJointCumulant (f i) g h k := by
  unfold fourthJointCumulant
  simp only [Finset.sum_mul, colorAverage_sum, Finset.sum_sub_distrib]

private theorem fourthJointCumulant_sum₂ {n c : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → (Fin n → Fin c) → ℝ) (f h k : (Fin n → Fin c) → ℝ) :
    fourthJointCumulant f (fun χ => ∑ i ∈ s, g i χ) h k =
      ∑ i ∈ s, fourthJointCumulant f (g i) h k := by
  unfold fourthJointCumulant
  simp only [Finset.mul_sum, Finset.sum_mul, colorAverage_sum, Finset.sum_sub_distrib]

private theorem fourthJointCumulant_sum₃ {n c : ℕ} {ι : Type*}
    (s : Finset ι) (h : ι → (Fin n → Fin c) → ℝ) (f g k : (Fin n → Fin c) → ℝ) :
    fourthJointCumulant f g (fun χ => ∑ i ∈ s, h i χ) k =
      ∑ i ∈ s, fourthJointCumulant f g (h i) k := by
  unfold fourthJointCumulant
  simp only [Finset.mul_sum, Finset.sum_mul, colorAverage_sum, Finset.sum_sub_distrib]

private theorem fourthJointCumulant_sum₄ {n c : ℕ} {ι : Type*}
    (s : Finset ι) (k : ι → (Fin n → Fin c) → ℝ) (f g h : (Fin n → Fin c) → ℝ) :
    fourthJointCumulant f g h (fun χ => ∑ i ∈ s, k i χ) =
      ∑ i ∈ s, fourthJointCumulant f g h (k i) := by
  unfold fourthJointCumulant
  simp only [Finset.mul_sum, Finset.sum_mul, colorAverage_sum, Finset.sum_sub_distrib]

private def normalizedCopyIndicator {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (F : Copy n) (χ : Fin n → Fin c) : ℝ :=
  (copyMonoIndicator F χ - (c : ℝ) * (1 / (c : ℝ)) ^ r) /
    Real.sqrt (countVariance c H G)

private theorem normalizedCount_eq_sum_copyIndicator {r n c : ℕ} (hr : 0 < r)
    (hc : 0 < c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (χ : Fin n → Fin c) :
    normalizedCount c H G χ = ∑ F ∈ copies H G, normalizedCopyIndicator H G F χ := by
  rw [normalizedCount, monochromaticCount_eq_sum, monochromaticCount_mean hr hc]
  rw [← show (∑ _F ∈ copies H G, (c : ℝ) * (1 / (c : ℝ)) ^ r) =
    (copies H G).card * ((c : ℝ) * (1 / (c : ℝ)) ^ r) by simp,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  rfl

/-- The expansion of the fourth cumulant into ordered quadruples of copies.
Repeated copies occur in this expansion as they do in the fourth power. -/
private theorem fourthMoment_sub_three_eq_sum_cumulant {r n c : ℕ} (hr : 2 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    fourthMoment c H G - 3 =
      ∑ A ∈ copies H G, ∑ B ∈ copies H G, ∑ D ∈ copies H G, ∑ E ∈ copies H G,
        fourthJointCumulant (normalizedCopyIndicator (c := c) H G A)
          (normalizedCopyIndicator H G B) (normalizedCopyIndicator H G D)
          (normalizedCopyIndicator H G E) := by
  let Z := normalizedCount c H G
  have hZ : fourthJointCumulant Z Z Z Z = fourthMoment c H G - 3 := by
    unfold fourthJointCumulant fourthMoment
    change colorAverage (fun χ => Z χ * Z χ * Z χ * Z χ) -
      colorAverage (fun χ => Z χ * Z χ) * colorAverage (fun χ => Z χ * Z χ) -
      colorAverage (fun χ => Z χ * Z χ) * colorAverage (fun χ => Z χ * Z χ) -
      colorAverage (fun χ => Z χ * Z χ) * colorAverage (fun χ => Z χ * Z χ) =
      colorAverage (fun χ => Z χ ^ 4) - 3
    have heq₂ : (fun χ => Z χ * Z χ) = (fun χ => Z χ ^ 2) := by
      funext χ
      ring
    have heq₄ : (fun χ => Z χ * Z χ * Z χ * Z χ) = (fun χ => Z χ ^ 4) := by
      funext χ
      ring
    rw [heq₂, heq₄, normalizedCount_secondMoment hr hc H G hCopies]
    ring
  rw [← hZ]
  have hfun : Z = fun χ => ∑ F ∈ copies H G, normalizedCopyIndicator H G F χ :=
    funext (normalizedCount_eq_sum_copyIndicator (by omega) (by omega) H G)
  rw [hfun, fourthJointCumulant_sum₁]
  simp only [fourthJointCumulant_sum₂]
  simp only [fourthJointCumulant_sum₃]
  simp only [fourthJointCumulant_sum₄]

private theorem vertexIncrement_orthogonal {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) {u v : Fin n} (h : u ≠ v) :
    colorAverage (fun χ : Fin n → Fin c => vertexIncrement H G u χ * vertexIncrement H G v χ) = 0 := by
  have forward {a b : Fin n} (hab : a < b) :
      colorAverage (fun χ : Fin n → Fin c => vertexIncrement H G a χ * vertexIncrement H G b χ) = 0 := by
    apply colorAverage_mul_eq_zero_of_sum_update (⟨0, hc⟩ : Fin c)
    · intro χ ψ hχ
      exact vertexIncrement_eq_of_prefix H G a (fun w hw => hχ w (ne_of_lt (hw.trans_lt hab)))
    · exact sum_update_vertexIncrement H G b
  rcases lt_or_gt_of_ne h with huv | hvu
  · exact forward huv
  · simpa only [mul_comm] using forward hvu

private def martingaleFourthSum {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ v : Fin n, colorAverage (fun χ : Fin n → Fin c => vertexIncrement H G v χ ^ 4)

/-- Expand the fourth-moment error term over supports with a common maximum. -/
private theorem martingaleFourthSum_eq_sum_supports {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    let supports := fun (v : Fin n) => ((copies H G).sigma (fun F =>
      F.1.powerset.filter (fun W => 2 ≤ W.card))).filter
        (fun a => a.2.max = (v : WithBot (Fin n)))
    let term := fun (a : Σ _ : Copy n, Finset (Fin n)) (χ : Fin n → Fin c) =>
      copySubsetKernel a.1.1 a.2 χ / Real.sqrt (countVariance c H G)
    martingaleFourthSum c H G =
      ∑ v : Fin n, ∑ a ∈ supports v, ∑ b ∈ supports v, ∑ u ∈ supports v, ∑ w ∈ supports v,
        colorAverage (fun χ => term a χ * (term b χ * (term u χ * term w χ))) := by
  dsimp only
  unfold martingaleFourthSum vertexIncrement
  apply Finset.sum_congr rfl
  intro v _
  simpa only [Finset.sum_sigma] using colorAverage_sum_fourth_filter
    ((copies H G).sigma (fun F => F.1.powerset.filter (fun W => 2 ≤ W.card)))
    (fun a => a.2.max = (v : WithBot (Fin n)))
    (fun a (χ : Fin n → Fin c) => copySubsetKernel a.1.1 a.2 χ)
    (Real.sqrt (countVariance c H G))

private def realizedQuadraticVariation {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  ∑ v : Fin n, vertexIncrement H G v χ ^ 2

private def martingaleQuadraticVariance {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ :=
  colorAverage (fun χ => (realizedQuadraticVariation c H G χ -
    colorAverage (realizedQuadraticVariation c H G)) ^ 2)

/-- The martingale increments have total second moment one, by orthogonality
and the normalization of the count. -/
private theorem realizedQuadraticVariation_mean {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty) :
    colorAverage (realizedQuadraticVariation c H G) = 1 := by
  classical
  have h := normalizedCount_secondMoment hr hc H G hCopies
  simp only [normalizedCount_eq_sum_vertexIncrement (by omega : 0 < r) (by omega : 0 < c),
    pow_two, Finset.sum_mul, Finset.mul_sum, colorAverage_sum] at h
  unfold realizedQuadraticVariation
  simp only [pow_two, colorAverage_sum]
  rw [← h]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) (fun v _ hvu =>
    vertexIncrement_orthogonal (by omega) H G hvu)]

/-- The two largest vertices of a support of size at least two are distinct. -/
private theorem exists_penultimate_vertex {n : ℕ} {W : Finset (Fin n)} {t : Fin n}
    (hmax : W.max = (t : WithBot (Fin n))) (hcard : 2 ≤ W.card) :
    ∃ a : Fin n, (W.erase t).max = (a : WithBot (Fin n)) ∧ a < t ∧
      ({a, t} : Finset (Fin n)) ⊆ W := by
  classical
  have ht := Finset.mem_of_max hmax
  have hne : (W.erase t).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ht]
    omega)
  obtain ⟨a, ha⟩ := Finset.max_of_nonempty hne
  obtain ⟨hat, haW⟩ := Finset.mem_erase.mp (Finset.mem_of_max ha)
  refine ⟨a, ha, lt_of_le_of_ne (Finset.le_max_of_eq haW hmax) hat, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx.elim (fun h => h.symm ▸ haW) (fun h => h.symm ▸ ht)

/-- Two supports meeting only at their maximum have different second-largest vertices. -/
private theorem penultimate_ne_of_inter_eq_singleton {n : ℕ} {W U : Finset (Fin n)}
    {a b t : Fin n} (hW : (W.erase t).max = (a : WithBot (Fin n)))
    (hU : (U.erase t).max = (b : WithBot (Fin n))) (hinter : W ∩ U = {t}) :
    a ≠ b := by
  classical
  rintro rfl
  obtain ⟨hat, haW⟩ := Finset.mem_erase.mp (Finset.mem_of_max hW)
  have haU := Finset.mem_of_mem_erase (Finset.mem_of_max hU)
  have h : a ∈ W ∩ U := Finset.mem_inter.mpr ⟨haW, haU⟩
  rw [hinter, Finset.mem_singleton] at h
  exact hat h

/-- A support with maximum `v` contains `v`. If a family of copy
vertex sets all contain the same support of size at least two, they share
two distinct vertices, one of which can be chosen to be `v`. -/
private theorem exists_second_shared_vertex {n k : ℕ}
    {W : Finset (Fin n)} {v : Fin n} (hmax : W.max = (v : WithBot (Fin n)))
    (hcard : 2 ≤ W.card) (S : Fin k → Finset (Fin n)) (hsub : ∀ i, W ⊆ S i) :
    ∃ u : Fin n, v ≠ u ∧ ∀ i, v ∈ S i ∧ u ∈ S i := by
  classical
  have hv : v ∈ W := Finset.mem_of_max hmax
  have hpos : 0 < (W.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨huv, huW⟩ := Finset.mem_erase.mp hu
  exact ⟨u, huv.symm, fun i => ⟨hsub i hv, hsub i huW⟩⟩

/-- If the two supports have a common maximum and intersect in at least two
vertices, every copy containing either support contains the same two vertices. -/
private theorem exists_second_shared_vertex_of_support_pair {n k : ℕ}
    {W U : Finset (Fin n)} {v : Fin n}
    (hW : W.max = (v : WithBot (Fin n))) (hU : U.max = (v : WithBot (Fin n)))
    (hcard : 2 ≤ (W ∩ U).card) (S : Fin k → Finset (Fin n))
    (hsub : ∀ i, W ⊆ S i ∨ U ⊆ S i) :
    ∃ u : Fin n, v ≠ u ∧ ∀ i, v ∈ S i ∧ u ∈ S i := by
  have hv : v ∈ W ∩ U := Finset.mem_inter.mpr
    ⟨Finset.mem_of_max hW, Finset.mem_of_max hU⟩
  have hmax : (W ∩ U).max = (v : WithBot (Fin n)) := by
    apply le_antisymm
    · rw [← hW]
      exact Finset.max_mono (fun _ hx => (Finset.mem_inter.mp hx).1)
    · exact Finset.le_max hv
  apply exists_second_shared_vertex hmax hcard S
  intro i x hx
  obtain ⟨hxW, hxU⟩ := Finset.mem_inter.mp hx
  exact (hsub i).elim (fun hw => hw hxW) (fun hu => hu hxU)

/-- In a fourth-moment term with one repeated support, a singleton
intersection with the two other supports forces a vertex of multiplicity one
when the two other supports are distinct and have equal size. -/
private theorem exists_unique_vertex_of_singleton_inter {n : ℕ}
    {W U V : Finset (Fin n)} {v : Fin n} (hv : v ∈ V)
    (hinter : W ∩ (U ∪ V) = {v}) (hcard : U.card = V.card) (hne : U ≠ V) :
    ∃ x ∈ U, x ∉ W ∧ x ∉ V := by
  classical
  have hnot : ¬ U ⊆ V := fun h =>
    hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  change ¬ (∀ ⦃x⦄, x ∈ U → x ∈ V) at hnot
  push_neg at hnot
  obtain ⟨x, hxU, hxV⟩ := hnot
  refine ⟨x, hxU, ?_, hxV⟩
  intro hxW
  have h : x ∈ W ∩ (U ∪ V) :=
    Finset.mem_inter.mpr ⟨hxW, Finset.mem_union_left _ hxU⟩
  rw [hinter, Finset.mem_singleton] at h
  exact hxV (h.symm ▸ hv)

private theorem goodTuple_of_fourShared {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ j, (F j).1.card = r)
    (hshared : IsTwoSharedTuple F) : IsGoodTuple r F := by
  classical
  obtain ⟨u, v, huv, h⟩ := hshared
  have hcard' : ({u, v} : Finset (Fin n)).card = 2 := by simp [huv]
  have hpair (i j : Fin 4) : 2 ≤ ((F i).1 ∩ (F j).1).card := by
    rw [← hcard']
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(h i).1, (h j).1⟩
    · exact Finset.mem_inter.mpr ⟨(h i).2, (h j).2⟩
  apply goodTuple_of_overlapping_pairs hr F hcard (hpair 0 1) (hpair 2 3)
  rw [← hcard']
  apply Finset.card_le_card
  intro w hw
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (h 0).1, Finset.mem_union_left _ (h 2).1⟩
  · exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (h 0).2, Finset.mem_union_left _ (h 2).2⟩

private theorem fourSharedJoinCount_le_good {r n : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    twoSharedJoinCount 4 H G ≤ goodJoinCount H G := by
  classical
  unfold twoSharedJoinCount goodJoinCount
  exact_mod_cast (Finset.card_le_card (by
    intro Q hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hcopies, hshared⟩ := (Finset.mem_filter.mp hF).2
    refine Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcopies, ?_⟩, rfl⟩
    exact goodTuple_of_fourShared hr F (fun j => copy_card (hcopies j)) hshared))

private theorem martingaleFourthSum_nonneg {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) : 0 ≤ martingaleFourthSum c H G :=
  Finset.sum_nonneg fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

private theorem martingaleQuadraticVariance_nonneg {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) : 0 ≤ martingaleQuadraticVariance c H G :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem sqrt_sqrt_join_ratio {Q R : ℝ} (hQ : 0 < Q) (hR : 0 ≤ R) :
    (Q * Real.sqrt Q * Real.sqrt (Real.sqrt R)) / Q ^ 2 =
      Real.rpow (R / Q ^ 2) (1 / 4 : ℝ) := by
  have hx : 0 ≤ R / Q ^ 2 := div_nonneg hR (sq_nonneg _)
  have hpow : Real.sqrt (Real.sqrt (R / Q ^ 2)) =
      Real.rpow (R / Q ^ 2) (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    congr 1
    norm_num
  rw [← hpow, Real.sqrt_div hR, Real.sqrt_sq hQ.le, Real.sqrt_div (Real.sqrt_nonneg _)]
  rw [div_eq_div_iff (pow_ne_zero 2 hQ.ne') (Real.sqrt_pos.2 hQ).ne']
  calc
    Q * Real.sqrt Q * Real.sqrt (Real.sqrt R) * Real.sqrt Q =
        Q * (Real.sqrt Q ^ 2) * Real.sqrt (Real.sqrt R) := by ring
    _ = _ := by rw [Real.sq_sqrt hQ.le]; ring

/-- Normalize the two martingale errors using the lower bound on the
variance and the ordered singleton-intersection estimate. -/
private theorem normalize_martingale_join_errors
    {A B v Q R G U c ℓ α β γ : ℝ}
    (hQ : 0 < Q) (hR : 0 ≤ R) (hG : 0 ≤ G) (hV : 0 < v) (hℓ : 0 < ℓ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hv : ℓ * Q ≤ v)
    (hU : U ≤ γ * (Q * Real.sqrt Q * Real.sqrt (Real.sqrt R)))
    (hA : A ≤ (c / Real.sqrt v) ^ 4 * (α * G + β * U))
    (hB : B ≤ A + 2 * (c / Real.sqrt v) ^ 4 * (α * G)) :
    let C := c ^ 4 / ℓ ^ 2 * (3 * α + β * γ)
    let E := G / Q ^ 2 + Real.rpow (R / Q ^ 2) (1 / 4 : ℝ)
    0 ≤ C ∧ A ≤ C * E ∧ B ≤ C * E := by
  let A₁ := α * G
  let A₂ := (β * γ) * (Q * Real.sqrt Q * Real.sqrt (Real.sqrt R))
  let E := G / Q ^ 2 + Real.rpow (R / Q ^ 2) (1 / 4 : ℝ)
  have hA₁ : 0 ≤ A₁ := mul_nonneg hα hG
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hE : 0 ≤ E := add_nonneg (div_nonneg hG (sq_nonneg _))
    (Real.rpow_nonneg (div_nonneg hR (sq_nonneg _)) _)
  have hU' : β * U ≤ A₂ := by
    simpa only [A₂, mul_assoc] using mul_le_mul_of_nonneg_left hU hβ
  have hA' : A ≤ (c / Real.sqrt v) ^ 4 * (A₁ + A₂) :=
    hA.trans (mul_le_mul_of_nonneg_left (add_le_add_left hU' _) (by positivity))
  have hB' : B ≤ (c / Real.sqrt v) ^ 4 * (3 * A₁ + A₂) := by
    calc
      B ≤ (c / Real.sqrt v) ^ 4 * (A₁ + A₂) + 2 * (c / Real.sqrt v) ^ 4 * A₁ :=
        hB.trans (add_le_add_right hA' _)
      _ = _ := by ring
  have hcommon : (c / Real.sqrt v) ^ 4 * (3 * A₁ + A₂) ≤
      (c ^ 4 / ℓ ^ 2 * (3 * α + β * γ)) * E := by
    rw [div_pow, show (Real.sqrt v) ^ 4 = ((Real.sqrt v) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hV.le]
    have hden : ℓ ^ 2 * Q ^ 2 ≤ v ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hℓ.le hQ.le) hv 2
    calc
      c ^ 4 / v ^ 2 * (3 * A₁ + A₂) ≤
        c ^ 4 / (ℓ ^ 2 * Q ^ 2) * (3 * A₁ + A₂) := by
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
      _ = c ^ 4 / ℓ ^ 2 * ((3 * α) * (G / Q ^ 2) +
          (β * γ) * ((Q * Real.sqrt Q * Real.sqrt (Real.sqrt R)) / Q ^ 2)) := by
            dsimp [A₁, A₂]
            ring
      _ ≤ _ := by
        rw [sqrt_sqrt_join_ratio hQ hR]
        dsimp only [E]
        rw [mul_assoc (c ^ 4 / ℓ ^ 2)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hβ hγ))
            (div_nonneg hG (sq_nonneg Q)))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.rpow_nonneg (div_nonneg hR (sq_nonneg Q)) _))
  refine ⟨by positivity, ?_, hB'.trans hcommon⟩
  exact hA'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (show A₁ ≤ 3 * A₁ by linarith) _) (by positivity)).trans hcommon)

/-- Numerical combination of the martingale normal approximation and the two
join-count estimates. The quantities are the ratios in (3.3) and (3.4). -/
private theorem quantitative_join_error {distance A B ratio fourRatio K₀ K₁ K₂ : ℝ}
    (hOne : distance ≤ 1) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hFour : 0 ≤ fourRatio) (hFour' : fourRatio ≤ ratio)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hCLT : distance ≤ K₀ * Real.rpow (A + B) (1 / 5 : ℝ))
    (hA : A ≤ K₁ * (ratio + Real.rpow fourRatio (1 / 4 : ℝ)))
    (hB : B ≤ K₂ * (ratio + Real.rpow fourRatio (1 / 4 : ℝ))) :
    distance ≤ max 1 (K₀ * Real.rpow (2 * (K₁ + K₂)) (1 / 5 : ℝ)) *
      Real.rpow ratio (1 / 20 : ℝ) := by
  let K := max 1 (K₀ * Real.rpow (2 * (K₁ + K₂)) (1 / 5 : ℝ))
  have hK : 1 ≤ K := le_max_left _ _
  have hratio : 0 ≤ ratio := hFour.trans hFour'
  by_cases hlarge : 1 ≤ ratio
  · exact hOne.trans (by
      simpa only [one_mul] using
        (mul_le_mul hK (Real.one_le_rpow hlarge (by norm_num))
          (show 0 ≤ (1 : ℝ) by norm_num) (zero_le_one.trans hK)))
  have hquarter : ratio ≤ Real.rpow ratio (1 / 4 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hratio (le_of_lt (lt_of_not_ge hlarge))
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hsum : A + B ≤ (2 * (K₁ + K₂)) * Real.rpow ratio (1 / 4 : ℝ) := by
    calc
      A + B ≤ (K₁ + K₂) * (ratio + Real.rpow fourRatio (1 / 4 : ℝ)) := by
        nlinarith [hA, hB]
      _ ≤ (K₁ + K₂) * (Real.rpow ratio (1 / 4 : ℝ) + Real.rpow ratio (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hquarter (Real.rpow_le_rpow hFour hFour' (by norm_num))) (add_nonneg hK₁ hK₂)
      _ = _ := by ring
  refine hCLT.trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg hA0 hB0) hsum
    (show (0 : ℝ) ≤ 1 / 5 by norm_num)) hK₀).trans ?_
  change K₀ * Real.rpow (2 * (K₁ + K₂) * Real.rpow ratio (1 / 4 : ℝ)) (1 / 5 : ℝ) ≤ _
  have hmul : Real.rpow (2 * (K₁ + K₂) * Real.rpow ratio (1 / 4 : ℝ)) (1 / 5 : ℝ) =
      Real.rpow (2 * (K₁ + K₂)) (1 / 5 : ℝ) *
        Real.rpow (Real.rpow ratio (1 / 4 : ℝ)) (1 / 5 : ℝ) :=
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hratio _)
  have hpow : Real.rpow (Real.rpow ratio (1 / 4 : ℝ)) (1 / 5 : ℝ) =
      Real.rpow ratio (1 / 20 : ℝ) := by
    convert (Real.rpow_mul hratio (1 / 4 : ℝ) (1 / 5 : ℝ)).symm using 1 <;> norm_num
  rw [hmul, hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hratio _)

private def supportMultiplicity {α ι : Type*} [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (W : Finset α) : ℕ :=
  (I.filter fun i => W ⊆ S i).card

private theorem supportWeight_eq_multiplicity {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) {W : Finset (Fin n)}
    (hW : 2 ≤ W.card) :
    supportWeight c H G W =
      (supportMultiplicity (copies H G) Prod.fst W : ℝ) *
        (1 / (c : ℝ)) ^ (r - W.card) := by
  classical
  unfold supportWeight supportMultiplicity
  simp only [hW, and_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem abs_supportTerm_le_multiplicity {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (χ : Fin n → Fin c) :
    |supportTerm H G W χ| ≤ (c : ℝ) * supportMultiplicity (copies H G) Prod.fst W := by
  classical
  by_cases hW : 2 ≤ W.card
  · rw [supportTerm, supportWeight_eq_multiplicity c H G hW, mul_assoc]
    have hbase : (1 : ℝ) / c ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast hc)).2
      simpa using (show (1 : ℝ) ≤ c by exact_mod_cast Nat.succ_le_of_lt hc)
    have hpow : (1 / (c : ℝ)) ^ (r - W.card) ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (1 : ℝ) / c) hbase (r - W.card)
    have hsum : |∑ b : Fin c, colorKernel W b χ| ≤ c := by
      calc
        |∑ b : Fin c, colorKernel W b χ| ≤ ∑ b : Fin c, |colorKernel W b χ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin c, (1 : ℝ) := Finset.sum_le_sum fun b _ => abs_colorKernel_le_one W b χ
        _ = c := by simp
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), mul_comm (c : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul hpow hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (Nat.cast_nonneg _)
  · simp [supportTerm, supportWeight, hW]
    positivity

/-- The sum of squared support multiplicities counts a pair of copies
together with a chosen subset of their common vertices. -/
private theorem sum_sq_supportMultiplicity {α ι : Type*} [Fintype α] [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) :
    (∑ W ∈ (Finset.univ : Finset (Finset α)).filter (fun W => 2 ≤ W.card),
      supportMultiplicity I S W ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I,
        (((S i ∩ S j).powerset).filter (fun W => 2 ≤ W.card)).card := by
  classical
  let U := (Finset.univ : Finset (Finset α)).filter (fun W => 2 ≤ W.card)
  let term (i j : ι) (W : Finset α) : ℕ :=
    if W ⊆ S i ∧ W ⊆ S j then 1 else 0
  have hweight (W : Finset α) :
      supportMultiplicity I S W ^ 2 = ∑ i ∈ I, ∑ j ∈ I, term i j W := by
    unfold supportMultiplicity
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : W ⊆ S i <;> by_cases hj : W ⊆ S j <;> simp [term, hi, hj]
  simp only [hweight]
  rw [show (Finset.univ : Finset (Finset α)).filter (fun W => 2 ≤ W.card) = U from rfl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hfilter : U.filter (fun W => W ⊆ S i ∧ W ⊆ S j) =
      ((S i ∩ S j).powerset).filter (fun W => 2 ≤ W.card) := by
    ext W
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_inter_iff]
    tauto
  unfold term
  rw [← Finset.sum_filter, hfilter]
  simp

/-- The weighted support sum is bounded by a constant times the number of
pairs with at least two shared vertices. This is the counting part of
the second comparison in (3.8). -/
private theorem sum_sq_supportMultiplicity_le {α ι : Type*} [Fintype α] [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (r : ℕ)
    (hsize : ∀ i ∈ I, (S i).card ≤ r) :
    (∑ W ∈ (Finset.univ : Finset (Finset α)).filter (fun W => 2 ≤ W.card),
      supportMultiplicity I S W ^ 2) ≤
      2 ^ r * ((I ×ˢ I).filter (fun p => 2 ≤ (S p.1 ∩ S p.2).card)).card := by
  classical
  rw [sum_sq_supportMultiplicity, Finset.card_eq_sum_ones, Finset.mul_sum,
    Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j _
  by_cases hh : 2 ≤ (S i ∩ S j).card
  · simp only [if_pos hh, mul_one]
    have hsub : (S i ∩ S j).card ≤ r :=
      (Finset.card_le_card (fun _ hw => (Finset.mem_inter.mp hw).1)).trans (hsize i hi)
    exact (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hsub)
  · simp only [if_neg hh, mul_zero]
    have he : ((S i ∩ S j).powerset.filter fun W => 2 ≤ W.card) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro W hW
      obtain ⟨hw, h2⟩ := Finset.mem_filter.mp hW
      exact hh (h2.trans (Finset.card_le_card (Finset.mem_powerset.mp hw)))
    simp [he]

/-- Summing multiplicities of extensions of a fixed support costs at most
the number of subsets of one copy. -/
private theorem sum_supportMultiplicity_extensions_le {α ι : Type*} [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (A : Finset (Finset α)) (P : Finset α)
    (hA : ∀ W ∈ A, P ⊆ W) {r : ℕ} (hS : ∀ i ∈ I, (S i).card ≤ r) :
    (∑ W ∈ A, supportMultiplicity I S W) ≤
      2 ^ r * supportMultiplicity I S P := by
  classical
  simp only [supportMultiplicity, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P ⊆ S i
  · simp only [if_pos hP, mul_one, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    calc
      (A.filter (fun W => W ⊆ S i)).card ≤ (S i).powerset.card :=
        Finset.card_le_card fun W hW => Finset.mem_powerset.mpr (Finset.mem_filter.mp hW).2
      _ ≤ 2 ^ r := by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by decide) (hS i hi)
  · simp only [if_neg hP, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun W hW => if_neg fun h => hP ((hA W hW).trans h))

/-- Squared support multiplicities in a family of extensions are controlled
by the squared multiplicity of the fixed support. -/
private theorem sum_sq_supportMultiplicity_extensions_le {α ι : Type*} [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (A : Finset (Finset α)) (P : Finset α)
    (hA : ∀ W ∈ A, P ⊆ W) {r : ℕ} (hS : ∀ i ∈ I, (S i).card ≤ r) :
    (∑ W ∈ A, (supportMultiplicity I S W : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ r * supportMultiplicity I S P) ^ 2 := by
  have hsum : (∑ W ∈ A, (supportMultiplicity I S W : ℝ)) ≤
      (2 : ℝ) ^ r * supportMultiplicity I S P := by
    exact_mod_cast sum_supportMultiplicity_extensions_le I S A P hA hS
  exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun W _ =>
    Nat.cast_nonneg (supportMultiplicity I S W))).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum 2)

/-- Bound the squared multiplicities of supports whose two largest vertices
are a given pair. -/
private theorem sum_sq_supportMultiplicity_penultimate_le {n : ℕ} {ι : Type*}
    (I : Finset ι) (S : ι → Finset (Fin n)) (A : Finset (Finset (Fin n)))
    {a t : Fin n} {r : ℕ} (hsize : ∀ i ∈ I, (S i).card ≤ r)
    (hA : ∀ W ∈ A, W.max = (t : WithBot (Fin n)) ∧
      (W.erase t).max = (a : WithBot (Fin n))) :
    (∑ W ∈ A, (supportMultiplicity I S W : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ r * supportMultiplicity I S ({a, t} : Finset (Fin n))) ^ 2 := by
  apply sum_sq_supportMultiplicity_extensions_le I S A _ _ hsize
  intro W hW x hx
  obtain ⟨ht, ha⟩ := hA W hW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_of_mem_erase (Finset.mem_of_max ha)
  · exact Finset.mem_of_max ht

/-- The ordered weighted-pair estimate in Lemma 3.5. The row sums are
decreasing in the vertex order, and `M` bounds an individual entry. -/
private theorem ordered_weighted_pairs_bound {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (M : ℝ) (hM : 0 ≤ M) (hmax : ∀ a b, w a b ≤ M)
    (horder : Antitone (fun t => ∑ b : Fin n, w t b)) :
    (∑ a : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t),
      w a t * ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t), w t b) ≤
        (∑ t : Fin n, ∑ b : Fin n, w t b) *
          Real.sqrt (M * ∑ t : Fin n, ∑ b : Fin n, w t b) := by
  classical
  let ξ := fun t : Fin n => ∑ b : Fin n, w t b
  let total := ∑ t : Fin n, ξ t
  have hξ (t : Fin n) : 0 ≤ ξ t := Finset.sum_nonneg (fun b _ => hw t b)
  have htot : 0 ≤ total := Finset.sum_nonneg fun t _ => hξ t
  have hdev (a t : Fin n) :
      (∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t), w t b) ≤ ξ t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b _ _ => hw t b)
  let part := fun a : Fin n => ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t),
      w a t * ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t), w t b
  have hpart0 (a : Fin n) : 0 ≤ part a := by
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (hw a t) (Finset.sum_nonneg fun b _ => hw t b)
  have hrow (a : Fin n) : part a ≤ ξ a ^ 2 := by
    calc
      part a ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t), w a t * ξ a := by
        apply Finset.sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left ((hdev a t).trans (horder (Finset.mem_filter.mp ht).2.le))
          (hw a t)
      _ = (∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t), w a t) * ξ a := (Finset.sum_mul ..).symm
      _ ≤ ξ a ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hw a t))
          (hξ a)
  have hglobal (a : Fin n) : part a ≤ M * total := by
    calc
      part a ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t), M * ξ t := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul (hmax a t) (hdev a t)
          (Finset.sum_nonneg fun b _ => hw t b) hM
      _ = M * ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t), ξ t := (Finset.mul_sum ..).symm
      _ ≤ M * total := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hξ t)) hM
  have hgeom (a : Fin n) : part a ≤ ξ a * Real.sqrt (M * total) := by
    have hs : part a ^ 2 ≤ (ξ a) ^ 2 * (M * total) := by
      rw [pow_two (part a)]
      exact mul_le_mul (hrow a) (hglobal a) (hpart0 a) (sq_nonneg _)
    calc
      part a = Real.sqrt (part a ^ 2) := (Real.sqrt_sq (hpart0 a)).symm
      _ ≤ Real.sqrt (ξ a ^ 2 * (M * total)) := Real.sqrt_le_sqrt hs
      _ = ξ a * Real.sqrt (M * total) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hξ a)]
  change (∑ a, part a) ≤ (∑ a, ξ a) * Real.sqrt (M * total)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => hgeom a

private theorem exists_ordered_weighted_pairs_bound {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (M : ℝ) (hM : 0 ≤ M) (hmax : ∀ a b, w a b ≤ M) :
    ∃ π : Equiv.Perm (Fin n),
      (∑ a : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t),
        w (π a) (π t) * ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t),
          w (π t) (π b)) ≤
      (∑ t : Fin n, ∑ b : Fin n, w t b) *
        Real.sqrt (M * ∑ t : Fin n, ∑ b : Fin n, w t b) := by
  classical
  let ξ := fun a : Fin n => ∑ b : Fin n, w a b
  let π := Tuple.sort (fun a => -ξ a)
  let w' := fun a b => w (π a) (π b)
  have hrow (a : Fin n) : (∑ b, w' a b) = ξ (π a) :=
    Equiv.sum_comp π (fun b => w (π a) b)
  have horder : Antitone (fun t => ∑ b : Fin n, w' t b) := by
    intro a b hab
    simp only [hrow]
    have h := Tuple.monotone_sort (fun a => -ξ a) hab
    change -ξ (π a) ≤ -ξ (π b) at h
    exact neg_le_neg_iff.mp h
  have htot : (∑ a : Fin n, ∑ b : Fin n, w' a b) = ∑ a : Fin n, ∑ b : Fin n, w a b := by
    simp only [hrow]
    exact Equiv.sum_comp π ξ
  refine ⟨π, ?_⟩
  have h := ordered_weighted_pairs_bound w' (fun a b => hw (π a) (π b))
    M hM (fun a b => hmax (π a) (π b)) horder
  rw [htot] at h
  exact h

private def relabelCopy {n : ℕ} (π : Equiv.Perm (Fin n)) (F : Copy n) : Copy n :=
  (F.1.image π, F.2.image (Prod.map π π))

private theorem relabelCopy_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) (F : Copy n) :
    relabelCopy π.symm (relabelCopy π F) = F := by
  have h₁ : (π.symm : Fin n → Fin n) ∘ π = id := by funext v; simp
  have h₂ : Prod.map π.symm π.symm ∘ Prod.map π π = id := by
    funext e
    rcases e with ⟨u, v⟩
    simp
  simp [relabelCopy, Finset.image_image, h₁, h₂]

private theorem relabelCopy_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (relabelCopy π) :=
  Function.LeftInverse.injective (relabelCopy_inverse π)

private theorem relabelCopy_imageCopy {r n : ℕ} (H : SimpleGraph (Fin r))
    (π : Equiv.Perm (Fin n)) (f : Fin r → Fin n) :
    relabelCopy π (imageCopy H f) = imageCopy H (π ∘ f) := by
  classical
  simp only [relabelCopy, imageCopy, Finset.image_image]
  rfl

private theorem copies_comap_image {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    (copies H (G.comap π)).image (relabelCopy π) = copies H G := by
  classical
  ext F
  constructor
  · rintro hF
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hinj, hadj⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨π ∘ f, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, π.injective.comp hinj, hadj⟩, (relabelCopy_imageCopy H π f).symm⟩
  · rintro hF
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hinj, hadj⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_image.mpr ⟨imageCopy H (π.symm ∘ f), ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨π.symm ∘ f, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, π.symm.injective.comp hinj, ?_⟩, rfl⟩
      intro u v h
      simpa only [SimpleGraph.comap_adj, Function.comp_apply, Equiv.apply_symm_apply] using hadj u v h
    · rw [relabelCopy_imageCopy]
      congr 1
      funext v
      simp

private theorem copy_mono_relabel_iff {n c : ℕ} (π : Equiv.Perm (Fin n))
    (F : Copy n) (χ : Fin n → Fin c) :
    (∀ u ∈ (relabelCopy π F).1, ∀ v ∈ (relabelCopy π F).1, χ u = χ v) ↔
      ∀ u ∈ F.1, ∀ v ∈ F.1, (χ ∘ π) u = (χ ∘ π) v := by
  classical
  constructor
  · intro h u hu v hv
    exact h (π u) (Finset.mem_image_of_mem _ hu) (π v) (Finset.mem_image_of_mem _ hv)
  · intro h u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact h a ha b hb

private theorem monochromaticCount_comap {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (χ : Fin n → Fin c) :
    monochromaticCount H (G.comap π) (χ ∘ π) = monochromaticCount H G χ := by
  classical
  let A := (copies H (G.comap π)).filter
    (fun F => ∀ u ∈ F.1, ∀ v ∈ F.1, (χ ∘ π) u = (χ ∘ π) v)
  let B := (copies H G).filter (fun F => ∀ u ∈ F.1, ∀ v ∈ F.1, χ u = χ v)
  have h : A.image (relabelCopy π) = B := by
    ext F
    constructor
    · rintro hF
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hq, hm⟩ := Finset.mem_filter.mp hQ
      refine Finset.mem_filter.mpr ⟨?_, (copy_mono_relabel_iff π Q χ).2 hm⟩
      rw [← copies_comap_image H G π]
      exact Finset.mem_image_of_mem _ hq
    · rintro hF
      obtain ⟨hF, hm⟩ := Finset.mem_filter.mp hF
      rw [← copies_comap_image H G π] at hF
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hF
      exact Finset.mem_image.mpr
        ⟨Q, Finset.mem_filter.mpr ⟨hQ, (copy_mono_relabel_iff π Q χ).1 hm⟩, rfl⟩
  change (A.card : ℝ) = B.card
  rw [← h, Finset.card_image_of_injective _ (relabelCopy_injective π)]

private theorem colorAverage_comp_perm {n c : ℕ} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Fin c) → ℝ) : colorAverage (fun χ => f (χ ∘ π)) = colorAverage f := by
  unfold colorAverage
  congr 1
  exact (Equiv.arrowCongr π.symm (Equiv.refl (Fin c))).sum_comp f

private theorem normalizedCount_comap {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (χ : Fin n → Fin c) :
    normalizedCount c H (G.comap π) (χ ∘ π) = normalizedCount c H G χ := by
  have hmean : colorAverage (monochromaticCount (c := c) H (G.comap π)) =
      colorAverage (monochromaticCount (c := c) H G) := by
    rw [← colorAverage_comp_perm π (monochromaticCount (c := c) H (G.comap π))]
    simp only [monochromaticCount_comap]
  have hvar : countVariance c H (G.comap π) = countVariance c H G := by
    unfold countVariance
    rw [← colorAverage_comp_perm π
      (fun ψ : Fin n → Fin c => (monochromaticCount H (G.comap π) ψ -
        colorAverage (monochromaticCount (c := c) H (G.comap π))) ^ 2)]
    simp only [monochromaticCount_comap, hmean]
  simp only [normalizedCount, monochromaticCount_comap, hmean, hvar]

private theorem normalizedCDF_comap {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (x : ℝ) :
    normalizedCDF c H (G.comap π) x = normalizedCDF c H G x := by
  classical
  unfold normalizedCDF
  rw [← colorAverage_comp_perm π (fun χ =>
    if normalizedCount c H (G.comap π) χ ≤ x then 1 else 0)]
  simp only [normalizedCount_comap]

private theorem relabelCopy_join {n k : ℕ} (π : Equiv.Perm (Fin n)) (F : Fin k → Copy n) :
    relabelCopy π (join F) = join (fun j => relabelCopy π (F j)) := by
  classical
  simp only [relabelCopy, join, Finset.biUnion_image]

private theorem IsTwoSharedTuple.relabel {n k : ℕ} {F : Fin k → Copy n}
    (h : IsTwoSharedTuple F) (π : Equiv.Perm (Fin n)) :
    IsTwoSharedTuple (fun j => relabelCopy π (F j)) := by
  obtain ⟨u, v, hne, h⟩ := h
  exact ⟨π u, π v, fun he => hne (π.injective he), fun j =>
    ⟨Finset.mem_image_of_mem _ (h j).1, Finset.mem_image_of_mem _ (h j).2⟩⟩

private theorem twoSharedTuple_relabel_iff {n k : ℕ} (π : Equiv.Perm (Fin n))
    (F : Fin k → Copy n) :
    IsTwoSharedTuple (fun j => relabelCopy π (F j)) ↔ IsTwoSharedTuple F := by
  constructor
  · intro h
    simpa only [relabelCopy_inverse] using h.relabel π.symm
  · exact fun h => h.relabel π

private theorem goodTuple_relabel_iff {n r : ℕ} (π : Equiv.Perm (Fin n))
    (F : Fin 4 → Copy n) :
    IsGoodTuple r (fun j => relabelCopy π (F j)) ↔ IsGoodTuple r F := by
  classical
  have hjoin : (join (fun j => relabelCopy π (F j))).1.card = (join F).1.card := by
    rw [← relabelCopy_join]
    exact Finset.card_image_of_injective _ π.injective
  have hpartial (i : Fin 4) :
      ((Finset.univ.erase i).biUnion (fun j => (relabelCopy π (F j)).1)).card =
        ((Finset.univ.erase i).biUnion (fun j => (F j).1)).card := by
    simp only [relabelCopy]
    rw [← Finset.biUnion_image, Finset.card_image_of_injective _ π.injective]
  have hunion (i j : Fin 4) :
      ((relabelCopy π (F i)).1 ∪ (relabelCopy π (F j)).1).card =
        ((F i).1 ∪ (F j).1).card := by
    simp only [relabelCopy]
    rw [← Finset.image_union, Finset.card_image_of_injective _ π.injective]
  simp only [IsGoodTuple, hjoin, hpartial, hunion]

private theorem joinCopies_comap_image {r n k : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (P : (Fin k → Copy n) → Prop)
    (hP : ∀ F, P (fun j => relabelCopy π (F j)) ↔ P F) :
    (joinCopies H (G.comap π) P).image (relabelCopy π) = joinCopies H G P := by
  classical
  ext Q
  constructor
  · intro hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ'
    obtain ⟨hc, hp⟩ := (Finset.mem_filter.mp hF).2
    refine Finset.mem_image.mpr ⟨(fun j => relabelCopy π (F j)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, (hP F).2 hp⟩⟩,
      (relabelCopy_join π F).symm⟩
    intro j
    rw [← copies_comap_image H G π]
    exact Finset.mem_image_of_mem _ (hc j)
  · intro hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hc, hp⟩ := (Finset.mem_filter.mp hF).2
    let F' := fun j => relabelCopy π.symm (F j)
    have hF' : (fun j => relabelCopy π (F' j)) = F := by
      funext j
      exact relabelCopy_inverse π.symm (F j)
    refine Finset.mem_image.mpr ⟨join F', ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨F', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, rfl⟩
      · intro j
        have hj := hc j
        rw [← copies_comap_image H G π] at hj
        obtain ⟨Q', hQ', he⟩ := Finset.mem_image.mp hj
        have hEq : Q' = F' j := (relabelCopy_injective π) (he.trans (congrFun hF' j).symm)
        exact hEq ▸ hQ'
      · exact (hP F').1 (hF'.symm ▸ hp)
    · rw [relabelCopy_join, hF']

private theorem goodJoinCount_comap {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    goodJoinCount H (G.comap π) = goodJoinCount H G := by
  unfold goodJoinCount
  rw [← joinCopies_comap_image H G π (IsGoodTuple r) (goodTuple_relabel_iff π),
    Finset.card_image_of_injective _ (relabelCopy_injective π)]

private theorem twoSharedJoinCount_comap {r n : ℕ} (k : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    twoSharedJoinCount k H (G.comap π) = twoSharedJoinCount k H G := by
  unfold twoSharedJoinCount
  rw [← joinCopies_comap_image H G π IsTwoSharedTuple (twoSharedTuple_relabel_iff π),
    Finset.card_image_of_injective _ (relabelCopy_injective π)]

private theorem kolmogorovDistance_comap {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    kolmogorovDistance c H (G.comap π) = kolmogorovDistance c H G := by
  simp only [kolmogorovDistance, normalizedCDF_comap]

/-- The quantitative step from the join-count bound to the fourth-moment
bound, once the fourth cumulant controls the normalized good-join count. -/
private theorem fourthMoment_error_of_join_control {r n c : ℕ} (hr : 3 ≤ r)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hCLT : kolmogorovDistance c H G ≤ K *
      Real.rpow (goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2) (1 / 20 : ℝ))
    (hControl : goodJoinCount H G ≤
      C * (fourthMoment c H G - 3) * (twoSharedJoinCount 2 H G) ^ 2) :
    kolmogorovDistance c H G ≤
      (K * Real.rpow C (1 / 20 : ℝ)) * Real.rpow (fourthMoment c H G - 3) (1 / 20 : ℝ) := by
  have hQ := twoSharedJoinCount_pos (show 2 ≤ r by omega) H G hCopies
  have hQ2 : 0 < (twoSharedJoinCount 2 H G) ^ 2 := pow_pos hQ 2
  have hgood : 0 ≤ goodJoinCount H G := by unfold goodJoinCount; positivity
  have hratio : goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2 ≤
      C * (fourthMoment c H G - 3) := (div_le_iff₀ hQ2).2 hControl
  have hmoment : 0 ≤ fourthMoment c H G - 3 :=
    nonneg_of_mul_nonneg_right ((div_nonneg hgood hQ2.le).trans hratio) hC
  calc
    kolmogorovDistance c H G ≤ K *
        Real.rpow (goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2) (1 / 20 : ℝ) := hCLT
    _ ≤ K * Real.rpow (C * (fourthMoment c H G - 3)) (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hgood hQ2.le) hratio (by norm_num)) hK.le
    _ = _ := by
      have hmul : Real.rpow (C * (fourthMoment c H G - 3)) (1 / 20 : ℝ) =
          Real.rpow C (1 / 20 : ℝ) * Real.rpow (fourthMoment c H G - 3) (1 / 20 : ℝ) :=
        Real.mul_rpow hC.le hmoment
      rw [hmul, mul_assoc]

/-- A single entry of a nonnegative finite vector is bounded by its Euclidean norm. -/
private theorem entry_le_sqrt_sum_sq {α : Type*} [Fintype α]
    (f : α → ℝ) (h : ∀ a, 0 ≤ f a) (a : α) :
    f a ≤ Real.sqrt (∑ x, f x ^ 2) := by
  have hsq : f a ^ 2 ≤ ∑ x, f x ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg (f x)) (Finset.mem_univ a)
  calc
    f a = Real.sqrt (f a ^ 2) := (Real.sqrt_sq (h a)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- Two factors supply the summation estimate while the remaining factors
are bounded pointwise. -/
private theorem sum_prod_le_of_pair_bound {α ι : Type*} [Fintype α]
    (I : Finset ι) (f : ι → α → ℝ) (bound : ι → ℝ)
    (hn : ∀ i ∈ I, ∀ a, 0 ≤ f i a) (hbound : ∀ i ∈ I, 0 ≤ bound i)
    (hentry : ∀ i ∈ I, ∀ a, f i a ≤ bound i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, (∑ a : α, f i a * f j a) ≤ bound i * bound j)
    (hI : 2 ≤ I.card) :
    (∑ a : α, ∏ i ∈ I, f i a) ≤ ∏ i ∈ I, bound i := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hcard := Finset.card_erase_of_mem hi
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (I.erase i).card by omega)
  let rest := (I.erase i).erase j
  have hrest (a : α) :
      (∏ k ∈ rest, f k a) ≤ ∏ k ∈ rest, bound k := by
    apply Finset.prod_le_prod
    · intro k hk
      exact hn k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)) a
    · intro k hk
      exact hentry k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)) a
  have hprod (g : ι → ℝ) :
      (∏ k ∈ I, g k) = (∏ k ∈ rest, g k) * (g j * g i) := by
    rw [← Finset.prod_erase_mul I g hi, ← Finset.prod_erase_mul (I.erase i) g hj, mul_assoc]
  calc
    (∑ a : α, ∏ k ∈ I, f k a) ≤
        ∑ a : α, (∏ k ∈ rest, bound k) * (f j a * f i a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [hprod]
      exact mul_le_mul_of_nonneg_right (hrest a)
        (mul_nonneg (hn j (Finset.mem_of_mem_erase hj) a) (hn i hi a))
    _ = (∏ k ∈ rest, bound k) * ∑ a : α, f j a * f i a := by rw [Finset.mul_sum]
    _ ≤ (∏ k ∈ rest, bound k) * (bound j * bound i) :=
      mul_le_mul_of_nonneg_left (hpair j (Finset.mem_of_mem_erase hj) i hi)
        (Finset.prod_nonneg fun k hk =>
          hbound k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
    _ = _ := (hprod bound).symm

/-- Eliminate one summed coordinate. Only the factors depending on that
coordinate need to be replaced by their summation bounds. -/
private theorem sum_prod_eliminate_coordinate_aux {α ι : Type*} [Fintype α] [DecidableEq ι]
    (I active : Finset ι) (ha : active ⊆ I) (hcard : 2 ≤ active.card)
    (f : ι → α → ℝ) (g bound : ι → ℝ)
    (hn : ∀ i ∈ I, ∀ x, 0 ≤ f i x) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hconst : ∀ i ∈ I, i ∉ active → ∀ x, f i x = g i)
    (hbound : ∀ i ∈ active, 0 ≤ bound i)
    (hentry : ∀ i ∈ active, ∀ a, f i a ≤ bound i)
    (hpair : ∀ i ∈ active, ∀ j ∈ active, (∑ a : α, f i a * f j a) ≤ bound i * bound j) :
    (∑ x : α, ∏ i ∈ I, f i x) ≤ ∏ i ∈ I, if i ∈ active then bound i else g i := by
  classical
  have hsplit (φ : ι → ℝ) : (∏ i ∈ I, φ i) =
      (∏ i ∈ I \ active, φ i) * ∏ i ∈ active, φ i :=
    (Finset.prod_sdiff ha).symm
  let C := ∏ i ∈ I \ active, g i
  have hC : 0 ≤ C := Finset.prod_nonneg fun i hi => hg i (Finset.mem_sdiff.mp hi).1
  calc
    (∑ x : α, ∏ i ∈ I, f i x) = C * ∑ x : α, ∏ i ∈ active, f i x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hsplit]
      congr 1
      exact Finset.prod_congr rfl fun i hi =>
        hconst i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 x
    _ ≤ C * ∏ i ∈ active, bound i :=
      mul_le_mul_of_nonneg_left (sum_prod_le_of_pair_bound active f bound
        (fun i hi => hn i (ha hi)) hbound hentry hpair hcard) hC
    _ = _ := by
      rw [hsplit]
      congr 1
      · exact Finset.prod_congr rfl fun i hi =>
          (if_neg (Finset.mem_sdiff.mp hi).2).symm
      · exact Finset.prod_congr rfl fun _ hi => (if_pos hi).symm

/-- The Cauchy–Schwarz specialization of coordinate elimination. -/
private theorem sum_prod_eliminate_coordinate {α ι : Type*} [Fintype α] [DecidableEq ι]
    (I active : Finset ι) (ha : active ⊆ I) (hcard : 2 ≤ active.card)
    (f : ι → α → ℝ) (g : ι → ℝ)
    (hn : ∀ i ∈ I, ∀ x, 0 ≤ f i x) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hconst : ∀ i ∈ I, i ∉ active → ∀ x, f i x = g i) :
    (∑ x : α, ∏ i ∈ I, f i x) ≤
      ∏ i ∈ I, if i ∈ active then Real.sqrt (∑ x : α, f i x ^ 2) else g i :=
  sum_prod_eliminate_coordinate_aux I active ha hcard f g _ hn hg hconst
    (fun _ _ => Real.sqrt_nonneg _)
    (fun i hi => entry_le_sqrt_sum_sq (f i) (hn i (ha hi)))
    (fun i _ j _ => Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (f i) (f j))

/-- The part of a support remaining after removing coordinate zero. -/
private def tailSupport {d : ℕ} (S : Finset (Fin (d + 1))) : Finset (Fin d) :=
  Finset.univ.filter (fun v => v.succ ∈ S)

@[simp] private theorem mem_tailSupport {d : ℕ} {S : Finset (Fin (d + 1))} {v : Fin d} :
    v ∈ tailSupport S ↔ v.succ ∈ S := by simp [tailSupport]

private def tailAssignment {d : ℕ} {α : Type*} {S : Finset (Fin (d + 1))}
    (x : S → α) : tailSupport S → α :=
  fun v => x ⟨v.1.succ, mem_tailSupport.mp v.2⟩

private def extendAssignment {d : ℕ} {α : Type*} {S : Finset (Fin (d + 1))}
    (a : α) (y : tailSupport S → α) : S → α :=
  fun v => Fin.cases (motive := fun w => w ∈ S → α) (fun _ => a)
    (fun w hw => y ⟨w, mem_tailSupport.mpr hw⟩) v.1 v.2

@[simp] private theorem tailAssignment_extend {d : ℕ} {α : Type*}
    {S : Finset (Fin (d + 1))} (a : α) (y : tailSupport S → α) :
    tailAssignment (extendAssignment a y) = y := by
  funext v
  simp [tailAssignment, extendAssignment]

private theorem extendAssignment_eq_of_head_absent {d : ℕ} {α : Type*}
    {S : Finset (Fin (d + 1))} (h : 0 ∉ S) (a b : α) (y : tailSupport S → α) :
    extendAssignment a y = extendAssignment b y := by
  funext v
  obtain ⟨v, hv⟩ := v
  refine Fin.cases ?_ (fun w hw => ?_) v hv
  · exact fun h0 => (h h0).elim
  · rfl

/-- Split assignments on a support into the color at zero and the assignment
on all remaining coordinates, when zero belongs to the support. -/
private def splitSupportAssignment {d : ℕ} (α : Type*) {S : Finset (Fin (d + 1))}
    (h : 0 ∈ S) : (S → α) ≃ α × (tailSupport S → α) where
  toFun x := (x ⟨0, h⟩, tailAssignment x)
  invFun p := extendAssignment p.1 p.2
  left_inv x := by
    funext v
    obtain ⟨v, hv⟩ := v
    refine Fin.cases ?_ (fun w hw => ?_) v hv
    · intro h0
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · exact tailAssignment_extend p.1 p.2

/-- If zero is outside the support, forgetting that coordinate loses no
information and leaves the same assignment space. -/
private def dropSupportAssignment {d : ℕ} {α : Type*} {S : Finset (Fin (d + 1))}
    (h : 0 ∉ S) (a₀ : α) : (S → α) ≃ (tailSupport S → α) where
  toFun := tailAssignment
  invFun := extendAssignment a₀
  left_inv x := by
    funext v
    obtain ⟨v, hv⟩ := v
    refine Fin.cases ?_ (fun w hw => ?_) v hv
    · exact fun h0 => (h h0).elim
    · rfl
  right_inv := tailAssignment_extend a₀

private theorem restrict_finCons {d : ℕ} {α : Type*} (S : Finset (Fin (d + 1)))
    (a : α) (y : Fin d → α) :
    (fun v : S => Fin.cons (α := fun _ => α) a y v.1) =
      extendAssignment a (fun v : tailSupport S => y v.1) := by
  funext v
  obtain ⟨v, hv⟩ := v
  refine Fin.cases ?_ (fun w hw => ?_) v hv
  · intro h0
    simp [extendAssignment]
  · simp [extendAssignment]

/-- Taking the Euclidean norm in the eliminated coordinate preserves the
squared norm over the full support. -/
private theorem sum_sq_eliminated_support {d : ℕ} {α : Type*} [Fintype α]
    {S : Finset (Fin (d + 1))} (a₀ : α) (f : (S → α) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ y : tailSupport S → α,
      (if 0 ∈ S then Real.sqrt (∑ a : α, f (extendAssignment a y) ^ 2)
        else f (extendAssignment a₀ y)) ^ 2) =
      ∑ x : S → α, f x ^ 2 := by
  classical
  by_cases h : 0 ∈ S
  · simp only [if_pos h, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← Fintype.sum_prod_type_right']
    exact (Fintype.sum_equiv (splitSupportAssignment α h).symm _ _
      (fun _ => rfl))
  · simp only [if_neg h]
    exact Fintype.sum_equiv (dropSupportAssignment h a₀).symm _ _ (fun _ => rfl)

/-- The weighted hypergraph inequality used in §5. Each coordinate belongs
to at least two supports. Repeated supports are allowed because the factors
are indexed by `I`. -/
private theorem sum_prod_support_le {α ι : Type*} [Fintype α] (a₀ : α)
    (d : ℕ) (I : Finset ι) (S : ι → Finset (Fin d))
    (f : (i : ι) → (S i → α) → ℝ)
    (hf : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hdegree : ∀ v : Fin d, 2 ≤ (I.filter fun i => v ∈ S i).card) :
    (∑ x : Fin d → α, ∏ i ∈ I, f i (fun v => x v.1)) ≤
      ∏ i ∈ I, Real.sqrt (∑ y : S i → α, f i y ^ 2) := by
  classical
  induction d with
  | zero =>
    let x₀ : Fin 0 → α := Fin.elim0
    have hx (x : Fin 0 → α) : x = x₀ := funext fun v => Fin.elim0 v
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _)
      (fun x _ h => (h (hx x)).elim)]
    apply Finset.prod_le_prod
    · intro i hi
      exact hf i hi _
    · intro i hi
      exact entry_le_sqrt_sum_sq (f i) (hf i hi) _
  | succ d ih =>
    let active := I.filter (fun i => (0 : Fin (d + 1)) ∈ S i)
    let f' (i : ι) (y : tailSupport (S i) → α) : ℝ :=
      if 0 ∈ S i then Real.sqrt (∑ a : α, f i (extendAssignment a y) ^ 2)
      else f i (extendAssignment a₀ y)
    have hf' (i : ι) (hi : i ∈ I) (y : tailSupport (S i) → α) : 0 ≤ f' i y := by
      unfold f'
      split
      · exact Real.sqrt_nonneg _
      · exact hf i hi _
    have hdegree' (v : Fin d) :
        2 ≤ (I.filter fun i => v ∈ tailSupport (S i)).card := by
      simpa only [mem_tailSupport] using hdegree v.succ
    calc
      (∑ x : Fin (d + 1) → α, ∏ i ∈ I, f i (fun v => x v.1)) =
          ∑ y : Fin d → α, ∑ a : α,
            ∏ i ∈ I, f i (extendAssignment a (fun v => y v.1)) := by
        rw [← Fintype.sum_prod_type_right']
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => α)).symm
        intro x
        apply Finset.prod_congr rfl
        intro i _
        have heq : Fin.cons (x 0) (Fin.tail x) = x :=
          (Fin.consEquiv (fun _ : Fin (d + 1) => α)).apply_symm_apply x
        change f i (fun v => x v.1) = f i (extendAssignment (x 0) (fun v => Fin.tail x v.1))
        rw [← restrict_finCons, heq]
      _ ≤ ∑ y : Fin d → α, ∏ i ∈ I, f' i (fun v => y v.1) := by
        apply Finset.sum_le_sum
        intro y _
        have hs := sum_prod_eliminate_coordinate I active (Finset.filter_subset _ _)
          (hdegree 0)
          (fun i a => f i (extendAssignment a (fun v => y v.1)))
          (fun i => f i (extendAssignment a₀ (fun v => y v.1)))
          (fun i hi _ => hf i hi _)
          (fun i hi => hf i hi _)
          (fun i hi hnot a => congrArg (f i)
            (extendAssignment_eq_of_head_absent
              (fun h0 => hnot (Finset.mem_filter.mpr ⟨hi, h0⟩)) a a₀ _))
        refine hs.trans_eq (Finset.prod_congr rfl ?_)
        intro i hi
        simp [f', active, hi]
      _ ≤ ∏ i ∈ I, Real.sqrt (∑ y : tailSupport (S i) → α, f' i y ^ 2) :=
        ih (fun i => tailSupport (S i)) f' hf' hdegree'
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        exact sum_sq_eliminated_support a₀ (f i) (hf i hi)

/-- Every vertex appearing in the tuple occurs in at least two of its
supports. Multiplicity is counted by the indices in the tuple. -/
private def NoSingleOccurrence {m n : ℕ} (W : Fin m → Finset (Fin n)) : Prop :=
  ∀ i : Fin m, ∀ v ∈ W i, ∃ j : Fin m, j ≠ i ∧ v ∈ W j

/-- If all four supports contain a common vertex, and the two pair unions
meet only there, cancellation can leave a term only when each pair repeats
its support. -/
private theorem paired_supports_eq_of_singleton_inter {n : ℕ}
    (W : Fin 4 → Finset (Fin n)) (t : Fin n) (ht : ∀ i, t ∈ W i)
    (hW : NoSingleOccurrence W)
    (hinter : (W 0 ∪ W 1) ∩ (W 2 ∪ W 3) = {t}) :
    W 0 = W 1 ∧ W 2 = W 3 ∧ W 0 ∩ W 2 = {t} := by
  classical
  have pair_subset {i j : Fin 4}
      (hout : ∀ k : Fin 4, k ≠ i → k ≠ j → ∀ {x}, x ∈ W i → x ∈ W k → x = t) :
      W i ⊆ W j := by
    intro x hx
    by_cases hxt : x = t
    · exact hxt.symm ▸ ht j
    · obtain ⟨k, hki, hk⟩ := hW i x hx
      by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact (hxt (hout k hki hkj hx hk)).elim
  have left_right {x : Fin n} (hL : x ∈ W 0 ∪ W 1) (hR : x ∈ W 2 ∪ W 3) : x = t := by
    have hx := Finset.mem_inter.mpr ⟨hL, hR⟩
    rwa [hinter, Finset.mem_singleton] at hx
  have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have h01 : W 0 = W 1 := by
    apply Finset.Subset.antisymm
    · apply pair_subset
      intro k hk0 hk1 x hx hk
      rcases cases k with rfl | rfl | rfl | rfl
      · exact (hk0 rfl).elim
      · exact (hk1 rfl).elim
      · exact left_right (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hk)
      · exact left_right (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hk)
    · apply pair_subset
      intro k hk1 hk0 x hx hk
      rcases cases k with rfl | rfl | rfl | rfl
      · exact (hk0 rfl).elim
      · exact (hk1 rfl).elim
      · exact left_right (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hk)
      · exact left_right (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hk)
  have h23 : W 2 = W 3 := by
    apply Finset.Subset.antisymm
    · apply pair_subset
      intro k hk2 hk3 x hx hk
      rcases cases k with rfl | rfl | rfl | rfl
      · exact left_right (Finset.mem_union_left _ hk) (Finset.mem_union_left _ hx)
      · exact left_right (Finset.mem_union_right _ hk) (Finset.mem_union_left _ hx)
      · exact (hk2 rfl).elim
      · exact (hk3 rfl).elim
    · apply pair_subset
      intro k hk3 hk2 x hx hk
      rcases cases k with rfl | rfl | rfl | rfl
      · exact left_right (Finset.mem_union_left _ hk) (Finset.mem_union_right _ hx)
      · exact left_right (Finset.mem_union_right _ hk) (Finset.mem_union_right _ hx)
      · exact (hk2 rfl).elim
      · exact (hk3 rfl).elim
  exact ⟨h01, h23, by simpa only [← h01, ← h23, Finset.union_idempotent] using hinter⟩

/-- A surviving four-support term at a fixed increment either gives a good
tuple of containing copies or consists of two repeated supports meeting
only at the increment vertex. -/
private theorem goodTuple_or_repeated_support_pair {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r)
    (W : Fin 4 → Finset (Fin n)) (hs : ∀ i, W i ⊆ (F i).1)
    (hsize : ∀ i, 2 ≤ (W i).card) (hW : NoSingleOccurrence W)
    (t : Fin n) (ht : ∀ i, t ∈ W i) :
    IsGoodTuple r F ∨ ∃ π : Equiv.Perm (Fin 4),
      W (π 0) = W (π 1) ∧ W (π 2) = W (π 3) ∧ W (π 0) ∩ W (π 2) = {t} := by
  classical
  have hfirst (i : Fin 4) :
      (join F).1.card - ((Finset.univ.erase i).biUnion (fun j => (F j).1)).card ≤ r - 2 := by
    apply (goodTuple_copyOverlap_iff hr F i (hcard i)).2
    refine (hsize i).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨j, hji, hj⟩ := hW i x hx
    exact Finset.mem_inter.mpr ⟨hs i hx, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hs j hj⟩⟩
  by_cases hgood : IsGoodTuple r F
  · exact Or.inl hgood
  · right
    have hbad : ¬ ∀ π : Equiv.Perm (Fin 4), (join F).1.card ≤
        ((F (π 0)).1 ∪ (F (π 1)).1).card + ((F (π 2)).1 ∪ (F (π 3)).1).card - 2 :=
      fun h => hgood ⟨hfirst, h⟩
    push_neg at hbad
    obtain ⟨π, hπ⟩ := hbad
    let L := (F (π 0)).1 ∪ (F (π 1)).1
    let R := (F (π 2)).1 ∪ (F (π 3)).1
    have hjoin : (join F).1 = L ∪ R := join_vertices_eq_pairUnions F π
    have hsmall : (L ∩ R).card ≤ 1 := by
      have hcount := Finset.card_union_add_card_inter L R
      change L.card + R.card - 2 < (join F).1.card at hπ
      rw [hjoin] at hπ
      omega
    let V := fun i => W (π i)
    have hsub : (V 0 ∪ V 1) ∩ (V 2 ∪ V 3) ⊆ L ∩ R :=
      Finset.inter_subset_inter (Finset.union_subset_union (hs (π 0)) (hs (π 1)))
        (Finset.union_subset_union (hs (π 2)) (hs (π 3)))
    have hsingle : (V 0 ∪ V 1) ∩ (V 2 ∪ V 3) = {t} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (ht (π 0)),
          Finset.mem_union_left _ (ht (π 2))⟩
      · simpa only [Finset.card_singleton] using (Finset.card_le_card hsub).trans hsmall
    have hV : NoSingleOccurrence V := by
      intro i x hx
      obtain ⟨j, hji, hj⟩ := hW (π i) x hx
      refine ⟨π.symm j, fun h => hji ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using congrArg π h
      · simpa only [V, Equiv.apply_symm_apply] using hj
    exact ⟨π, paired_supports_eq_of_singleton_inter V t (fun i => ht (π i)) hV hsingle⟩

/-- For two squared increments at distinct vertices, every crossed pairing
of the four supports shares both increment vertices. -/
private theorem quadratic_crossed_pairings_card_ge_two {n : ℕ}
    (W : Fin 4 → Finset (Fin n)) {t u : Fin n} (htu : t ≠ u)
    (ht : t ∈ W 0 ∧ t ∈ W 1) (hu : u ∈ W 2 ∧ u ∈ W 3) :
    2 ≤ ((W 0 ∪ W 2) ∩ (W 1 ∪ W 3)).card ∧
    2 ≤ ((W 0 ∪ W 3) ∩ (W 1 ∪ W 2)).card := by
  classical
  have aux (L R : Finset (Fin n)) (hL : t ∈ L ∧ u ∈ L)
      (hR : t ∈ R ∧ u ∈ R) : 2 ≤ (L ∩ R).card := by
    rw [← show ({t, u} : Finset (Fin n)).card = 2 by simp [htu]]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hL.1, hR.1⟩
    · exact Finset.mem_inter.mpr ⟨hL.2, hR.2⟩
  constructor <;> apply aux
  · exact ⟨Finset.mem_union_left _ ht.1, Finset.mem_union_right _ hu.1⟩
  · exact ⟨Finset.mem_union_left _ ht.2, Finset.mem_union_right _ hu.2⟩
  · exact ⟨Finset.mem_union_left _ ht.1, Finset.mem_union_right _ hu.2⟩
  · exact ⟨Finset.mem_union_left _ ht.2, Finset.mem_union_right _ hu.1⟩

/-- The three unordered partitions of four indices into pairs. -/
private theorem four_pair_partitions :
    ∀ a b d e : Fin 4, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      let P := ({a, b} : Finset (Fin 4))
      let Q := ({d, e} : Finset (Fin 4))
      (P = {0, 1} ∧ Q = {2, 3}) ∨ (P = {2, 3} ∧ Q = {0, 1}) ∨
      (P = {0, 2} ∧ Q = {1, 3}) ∨ (P = {1, 3} ∧ Q = {0, 2}) ∨
      (P = {0, 3} ∧ Q = {1, 2}) ∨ (P = {1, 2} ∧ Q = {0, 3}) := by
  decide

/-- If every support vertex appears twice and all three pairings have at
least two shared vertices across their pair unions, the containing copies
are a good tuple. -/
private theorem goodTuple_of_support_pairings {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hc : ∀ i, (F i).1.card = r)
    (W : Fin 4 → Finset (Fin n)) (hs : ∀ i, W i ⊆ (F i).1)
    (hsize : ∀ i, 2 ≤ (W i).card) (hW : NoSingleOccurrence W)
    (h01 : 2 ≤ ((W 0 ∪ W 1) ∩ (W 2 ∪ W 3)).card)
    (h02 : 2 ≤ ((W 0 ∪ W 2) ∩ (W 1 ∪ W 3)).card)
    (h03 : 2 ≤ ((W 0 ∪ W 3) ∩ (W 1 ∪ W 2)).card) :
    IsGoodTuple r F := by
  classical
  constructor
  · intro i
    apply (goodTuple_copyOverlap_iff hr F i (hc i)).2
    refine (hsize i).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨j, hji, hj⟩ := hW i x hx
    exact Finset.mem_inter.mpr ⟨hs i hx, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hs j hj⟩⟩
  · intro π
    have distinct {a b : Fin 4} (h : a ≠ b) : π a ≠ π b := fun hab => h (π.injective hab)
    have hp := four_pair_partitions (π 0) (π 1) (π 2) (π 3)
      (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
      (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
    let U := fun P : Finset (Fin 4) => P.biUnion W
    have hU (a b : Fin 4) : U {a, b} = W a ∪ W b := by
      ext v
      simp [U, Finset.mem_biUnion]
    have hh : 2 ≤ (U {π 0, π 1} ∩ U {π 2, π 3}).card := by
      rcases hp with h | h | h | h | h | h
      all_goals rw [h.1, h.2, hU, hU]
      · exact h01
      · simpa only [Finset.inter_comm] using h01
      · exact h02
      · simpa only [Finset.inter_comm] using h02
      · exact h03
      · simpa only [Finset.inter_comm] using h03
    rw [hU, hU] at hh
    have hcopy := hh.trans (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.union_subset_union (hs (π 0)) (hs (π 1)))
        (Finset.union_subset_union (hs (π 2)) (hs (π 3)))))
    rw [join_vertices_eq_pairUnions F π]
    have he := Finset.card_union_add_card_inter
      ((F (π 0)).1 ∪ (F (π 1)).1) ((F (π 2)).1 ∪ (F (π 3)).1)
    omega

/-- At distinct increment vertices, only the original pairing can prevent
the containing copies from forming a good tuple. -/
private theorem goodTuple_of_distinct_increment_vertices {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hc : ∀ i, (F i).1.card = r)
    (W : Fin 4 → Finset (Fin n)) (hs : ∀ i, W i ⊆ (F i).1)
    (hsize : ∀ i, 2 ≤ (W i).card) (hW : NoSingleOccurrence W)
    {t u : Fin n} (htu : t ≠ u) (ht : t ∈ W 0 ∧ t ∈ W 1) (hu : u ∈ W 2 ∧ u ∈ W 3)
    (h01 : 2 ≤ ((W 0 ∪ W 1) ∩ (W 2 ∪ W 3)).card) : IsGoodTuple r F := by
  obtain ⟨h02, h03⟩ := quadratic_crossed_pairings_card_ge_two W htu ht hu
  exact goodTuple_of_support_pairings hr F hc W hs hsize hW h01 h02 h03

private theorem card_filter_ge_two {m n : ℕ} {W : Fin m → Finset (Fin n)}
    (hW : NoSingleOccurrence W) {i : Fin m} {v : Fin n} (hv : v ∈ W i) :
    2 ≤ (Finset.univ.filter fun j => v ∈ W j).card := by
  classical
  obtain ⟨j, hji, hjv⟩ := hW i v hv
  have hs : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k => v ∈ W k) := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩
  simpa [hji.symm] using Finset.card_le_card hs

/-- Relabel the union of the supports by an initial segment. The size of that
segment is bounded by the number of supports times their maximum size. -/
private theorem exists_overlap_pattern {m n r : ℕ} (W : Fin m → Finset (Fin n))
    (hsize : ∀ i, (W i).card ≤ r) (hW : NoSingleOccurrence W) :
    ∃ (d : ℕ) (P : Fin m → Finset (Fin d)) (x : Fin d → Fin n),
      d ≤ m * r ∧ Function.Injective x ∧
        (∀ v : Fin d, 2 ≤ (Finset.univ.filter (fun j => v ∈ P j)).card) ∧
        ∀ j, (P j).image x = W j := by
  classical
  let U := Finset.univ.biUnion W
  have hU : U.card ≤ m * r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ W r (fun j _ => hsize j)
  let e : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let x : Fin U.card → Fin n := fun v => (e.symm v).1
  let P : Fin m → Finset (Fin U.card) :=
    fun j => Finset.univ.filter (fun v => x v ∈ W j)
  refine ⟨U.card, P, x, hU, ?_, ?_, ?_⟩
  · intro u v huv
    exact e.symm.injective (Subtype.ext huv)
  · intro v
    have hvU : x v ∈ U := (e.symm v).2
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hvU
    simpa only [P, Finset.mem_filter, Finset.mem_univ, true_and] using
      card_filter_ge_two hW hj
  · intro j
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hv).2
    · intro hu
      have hU' : u ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
      let v := e ⟨u, hU'⟩
      have hx : x v = u := by simp [x, v]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx.symm ▸ hu⟩, hx⟩

/-- All possible tuples can be covered by the images of finitely many patterns.
The outer indexing sets depend only on the moment order and support size. -/
private def overlapPatternImages (m n r : ℕ) : Finset (Fin m → Finset (Fin n)) := by
  classical
  exact (Finset.range (m * r + 1)).biUnion fun d =>
    ((Finset.univ : Finset (Fin m → Finset (Fin d))).filter
      (fun P => ∀ v : Fin d, 2 ≤ (Finset.univ.filter (fun j => v ∈ P j)).card)).biUnion
      fun P => (Finset.univ : Finset (Fin d → Fin n)).image (fun x j => (P j).image x)

private theorem mem_overlapPatternImages {m n r : ℕ} (W : Fin m → Finset (Fin n))
    (hsize : ∀ i, (W i).card ≤ r) (hW : NoSingleOccurrence W) :
    W ∈ overlapPatternImages m n r := by
  classical
  obtain ⟨d, P, x, hd, _, hdeg, hW'⟩ := exists_overlap_pattern W hsize hW
  unfold overlapPatternImages
  exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩,
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, funext hW'⟩⟩⟩

private def assignmentImage {d n : ℕ} {S : Finset (Fin d)}
    (x : S → Fin n) : Finset (Fin n) :=
  Finset.univ.image x

private theorem card_assignmentImage_fiber {d n : ℕ} (S : Finset (Fin d))
    (T : Finset (Fin n)) :
    ((Finset.univ : Finset (S → Fin n)).filter
      (fun x => assignmentImage x = T)).card ≤ (d + 1) ^ d := by
  classical
  let fiber := (Finset.univ : Finset (S → Fin n)).filter
    (fun x => assignmentImage x = T)
  change fiber.card ≤ _
  by_cases h : fiber.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hxT : assignmentImage x = T := (Finset.mem_filter.mp hx).2
    have hS : S.card ≤ d := by
      simpa using (Finset.card_le_univ S)
    have hT : T.card ≤ d := by
      rw [← hxT]
      unfold assignmentImage
      exact Finset.card_image_le.trans (by simpa [Fintype.card_coe] using hS)
    let restrictToImage : fiber → (S → T) := fun z v =>
      ⟨z.1 v, (Finset.mem_filter.mp z.2).2 ▸
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
    have hinj : Function.Injective restrictToImage := by
      intro a b hab
      apply Subtype.ext
      funext v
      exact congrArg (fun h : S → T => (h v).1) hab
    calc
      fiber.card ≤ T.card ^ S.card := by
        simpa [Fintype.card_fun, Fintype.card_coe] using
          Fintype.card_le_of_injective restrictToImage hinj
      _ ≤ (d + 1) ^ S.card := Nat.pow_le_pow_left (by omega) _
      _ ≤ (d + 1) ^ d := Nat.pow_le_pow_right (by omega) hS
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Passing from labeled assignments of one support to its image costs a
multiplicity depending only on the number of pattern vertices. -/
private theorem sum_sq_weight_assignmentImage {d n : ℕ} (S : Finset (Fin d))
    (D : Finset (Fin n) → ℝ) :
    (∑ x : S → Fin n, D (assignmentImage x) ^ 2) ≤
      ((d + 1 : ℕ) ^ d : ℝ) * ∑ T : Finset (Fin n), D T ^ 2 := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ (fun x : S → Fin n => assignmentImage x)
      (fun T => D T ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast card_assignmentImage_fiber S T

/-- A fixed overlap pattern contributes at most the product of the Euclidean
norms of its support weights, with the assignment multiplicity included. -/
private theorem overlapPattern_weight_bound {m d n : ℕ} (a₀ : Fin n)
    (P : Fin m → Finset (Fin d))
    (hP : ∀ v : Fin d, 2 ≤ (Finset.univ.filter (fun j => v ∈ P j)).card)
    (D : Finset (Fin n) → ℝ) (hD : ∀ T, 0 ≤ D T) :
    (∑ x : Fin d → Fin n, ∏ j : Fin m, D ((P j).image x)) ≤
      Real.sqrt (((d + 1 : ℕ) ^ d : ℝ) * ∑ T : Finset (Fin n), D T ^ 2) ^ m := by
  classical
  have himage (x : Fin d → Fin n) (j : Fin m) :
      assignmentImage (fun v : P j => x v.1) = (P j).image x := by
    ext u
    simp only [assignmentImage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hbase := sum_prod_support_le a₀ d Finset.univ P
    (fun j y => D (assignmentImage y)) (fun _ _ _ => hD _) hP
  simp only [himage] at hbase
  refine hbase.trans ?_
  let B := Real.sqrt (((d + 1 : ℕ) ^ d : ℝ) * ∑ T : Finset (Fin n), D T ^ 2)
  have hprod :
      (∏ j : Fin m, Real.sqrt (∑ x : P j → Fin n, D (assignmentImage x) ^ 2)) ≤
        ∏ _ : Fin m, B :=
    Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun j _ =>
      Real.sqrt_le_sqrt (sum_sq_weight_assignmentImage (P j) D))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, B] using hprod

private theorem sum_biUnion_nonneg_le {ι β : Type*} [DecidableEq β]
    (I : Finset ι) (A : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ I.biUnion A, f b) ≤ ∑ i ∈ I, ∑ b ∈ A i, f b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := A i) (s₂ := I.biUnion A) (f := f)
    have hnonneg : 0 ≤ ∑ b ∈ A i ∩ I.biUnion A, f b :=
      Finset.sum_nonneg fun b _ => hf b
    linarith

/-- Group pairs of supports meeting only at their common maximum by their
distinct penultimate vertices. -/
private theorem sum_singleton_overlap_le {n : ℕ} (t : Fin n)
    (f : Finset (Fin n) → ℝ) (hf : ∀ W, 0 ≤ f W) :
    let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
      2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
    let cell := fun a : Fin n => A.filter (fun W => (W.erase t).max = (a : WithBot (Fin n)))
    let J := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2)
    (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ∩ p.2 = {t}), f p.1 * f p.2) ≤
      ∑ p ∈ J, (∑ W ∈ cell p.1, f W) * (∑ U ∈ cell p.2, f U) := by
  classical
  dsimp only
  let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
    2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let cell := fun a : Fin n => A.filter (fun W => (W.erase t).max = (a : WithBot (Fin n)))
  let J := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2)
  let B := fun p : Fin n × Fin n => cell p.1 ×ˢ cell p.2
  change (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ∩ p.2 = {t}), f p.1 * f p.2) ≤ _
  have hsub : (A ×ˢ A).filter (fun p => p.1 ∩ p.2 = {t}) ⊆ J.biUnion B := by
    intro p hp
    obtain ⟨hpA, hinter⟩ := Finset.mem_filter.mp hp
    obtain ⟨hW, hU⟩ := Finset.mem_product.mp hpA
    obtain ⟨hWcard, hWmax⟩ := (Finset.mem_filter.mp hW).2
    obtain ⟨hUcard, hUmax⟩ := (Finset.mem_filter.mp hU).2
    obtain ⟨a, ha, hat, _⟩ := exists_penultimate_vertex hWmax hWcard
    obtain ⟨b, hb, hbt, _⟩ := exists_penultimate_vertex hUmax hUcard
    refine Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat, hbt,
        penultimate_ne_of_inter_eq_singleton ha hb hinter⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hW, ha⟩,
        Finset.mem_filter.mpr ⟨hU, hb⟩⟩
  have hn (p : Finset (Fin n) × Finset (Fin n)) : 0 ≤ f p.1 * f p.2 :=
    mul_nonneg (hf _) (hf _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hn p)).trans ?_
  refine (sum_biUnion_nonneg_le J B _ hn).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p _
  simp only [B, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private def validOverlapPatterns (m d : ℕ) : Finset (Fin m → Finset (Fin d)) := by
  classical
  exact Finset.univ.filter fun P =>
    ∀ v : Fin d, 2 ≤ (Finset.univ.filter (fun j => v ∈ P j)).card

/-- The sum of products over supports with no single occurrence is bounded
by finitely many fixed-pattern contributions. -/
private theorem sum_overlapPatternImages_weight {m n r : ℕ} (a₀ : Fin n)
    (D : Finset (Fin n) → ℝ) (hD : ∀ T, 0 ≤ D T) :
    (∑ W ∈ overlapPatternImages m n r, ∏ j : Fin m, D (W j)) ≤
      ∑ d ∈ Finset.range (m * r + 1), (validOverlapPatterns m d).card *
        Real.sqrt (((d + 1 : ℕ) ^ d : ℝ) * ∑ T : Finset (Fin n), D T ^ 2) ^ m := by
  classical
  let weight (W : Fin m → Finset (Fin n)) : ℝ := ∏ j : Fin m, D (W j)
  have hweight (W : Fin m → Finset (Fin n)) : 0 ≤ weight W :=
    Finset.prod_nonneg (fun j _ => hD (W j))
  let images (d : ℕ) (P : Fin m → Finset (Fin d)) :=
    (Finset.univ : Finset (Fin d → Fin n)).image (fun x j => (P j).image x)
  change (∑ W ∈ (Finset.range (m * r + 1)).biUnion
    (fun d => (validOverlapPatterns m d).biUnion (images d)), weight W) ≤ _
  refine (sum_biUnion_nonneg_le _ _ weight hweight).trans ?_
  apply Finset.sum_le_sum
  intro d _
  refine (sum_biUnion_nonneg_le _ _ weight hweight).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro P hP
  have hdegree := (Finset.mem_filter.mp hP).2
  exact (Finset.sum_image_le_of_nonneg (fun W _ => hweight W)).trans
    (overlapPattern_weight_bound a₀ P hdegree D hD)

private def normalizedSupportTerm {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  supportTerm H G W χ / Real.sqrt (countVariance c H G)

private theorem normalizedCount_eq_sum_normalizedSupport {r n c : ℕ}
    (hr : 0 < r) (hc : 0 < c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (χ : Fin n → Fin c) :
    normalizedCount c H G χ = ∑ W : Finset (Fin n), normalizedSupportTerm H G W χ := by
  rw [normalizedCount, centered_count_eq_sum_support hr hc, Finset.sum_div]
  rfl

private def normalizedSupportNorm {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : ℝ :=
  Real.sqrt (colorAverage (fun χ => normalizedSupportTerm H G W (χ : Fin n → Fin c) ^ 2))


private theorem colorAverage_nonneg {n c : ℕ} (f : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) : 0 ≤ colorAverage f :=
  div_nonneg (Finset.sum_nonneg fun χ _ => hf χ) (by positivity)

private theorem normalizedSupportNorm_sum_sq {r n c : ℕ} (hr : 2 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    ∑ W : Finset (Fin n), normalizedSupportNorm c H G W ^ 2 = 1 := by
  have hv := countVariance_pos hr hc H G hCopies
  have hterm (W : Finset (Fin n)) : normalizedSupportNorm c H G W ^ 2 =
      colorAverage (fun χ : Fin n → Fin c => supportTerm H G W χ ^ 2) /
        countVariance c H G := by
    unfold normalizedSupportNorm normalizedSupportTerm
    rw [Real.sq_sqrt (colorAverage_nonneg _ fun _ => sq_nonneg _)]
    simp only [div_pow]
    simp only [Real.sq_sqrt hv.le, div_eq_mul_inv, colorAverage_mul_const]
  rw [Finset.sum_congr rfl (fun W _ => hterm W), ← Finset.sum_div,
    ← countVariance_eq_sum_support (show 0 < r by omega) (show 0 < c by omega),
    div_self hv.ne']

/-- Averaging a function of a subset of colors is the same as averaging
over assignments on that subset. -/
private theorem colorAverage_restrict {n c : ℕ} (hc : 0 < c) (W : Finset (Fin n))
    (f : (W → Fin c) → ℝ) :
    colorAverage (fun χ => f (fun v : W => χ v.1)) =
      (∑ x : W → Fin c, f x) / (c : ℝ) ^ W.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun v : Fin n => v ∈ W) (fun _ => Fin c)
  let B := {v : Fin n // v ∉ W} → Fin c
  have hcard : (c : ℝ) ^ n = (c : ℝ) ^ W.card * (Fintype.card B : ℝ) := by
    have h := Fintype.card_congr e
    norm_cast
    simpa [B, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] using h
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    letI : Nonempty B := ⟨fun _ => ⟨0, hc⟩⟩
    exact ne_of_gt (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B))
  have hcW : (c : ℝ) ^ W.card ≠ 0 := (pow_pos (by exact_mod_cast hc) _).ne'
  have hsum : (∑ χ : Fin n → Fin c, f (fun v : W => χ v.1)) =
      ∑ p : (W → Fin c) × B, f p.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold colorAverage
  rw [hsum, Fintype.sum_prod_type, hcard]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← Finset.mul_sum]
  field_simp [hB, hcW] <;> ring

private def supportTermOn {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : W → Fin c) : ℝ :=
  (supportWeight c H G W * ∑ b : Fin c, ∏ v : W, centeredColor (x v) b) /
    Real.sqrt (countVariance c H G)

private theorem normalizedSupportTerm_restrict {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (χ : Fin n → Fin c) :
    normalizedSupportTerm H G W χ = supportTermOn H G W (fun v : W => χ v.1) := by
  classical
  simp only [normalizedSupportTerm, supportTerm, supportTermOn, colorKernel]
  have hprod (b : Fin c) : (∏ v : W, centeredColor (χ v.1) b) =
      ∏ v ∈ W, centeredColor (χ v) b :=
    Finset.prod_coe_sort (s := W) (f := fun v => centeredColor (χ v) b)
  simp only [hprod]

/-- A support kernel is bounded pointwise by its normalized Euclidean norm
times the square root of the number of colorings of its support. -/
private theorem abs_normalizedSupportTerm_le {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (χ : Fin n → Fin c) :
    |normalizedSupportTerm H G W χ| ≤
      Real.sqrt ((c : ℝ) ^ W.card) * normalizedSupportNorm c H G W := by
  rw [normalizedSupportTerm_restrict]
  have hsq : |supportTermOn H G W (fun v : W => χ v.1)| ^ 2 ≤
      ∑ x : W → Fin c, supportTermOn H G W x ^ 2 := by
    rw [sq_abs]
    exact Finset.single_le_sum (fun x _ => sq_nonneg (supportTermOn H G W x))
      (Finset.mem_univ _)
  have hC : 0 < (c : ℝ) ^ W.card := pow_pos (by exact_mod_cast hc) _
  calc
    |supportTermOn H G W (fun v : W => χ v.1)| =
        Real.sqrt (|supportTermOn H G W (fun v : W => χ v.1)| ^ 2) :=
      (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ x : W → Fin c, supportTermOn H G W x ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by
      unfold normalizedSupportNorm
      simp_rw [normalizedSupportTerm_restrict]
      rw [colorAverage_restrict hc W (fun x => supportTermOn H G W x ^ 2)]
      rw [← Real.sqrt_mul hC.le]
      congr 1
      field_simp [hC.ne']

private theorem colorAverage_const {n c : ℕ} (hc : 0 < c) (d : ℝ) :
    colorAverage (fun _ : Fin n → Fin c => d) = d := by
  have hN : 0 < (c : ℝ) ^ n := pow_pos (by exact_mod_cast hc) _
  rw [colorAverage, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  exact (div_eq_iff hN.ne').2 (mul_comm _ _)

private theorem normalizedSupportTerm_eq_zero_of_large {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) {W : Finset (Fin n)}
    (hW : r < W.card) (χ : Fin n → Fin c) :
    normalizedSupportTerm H G W χ = 0 := by
  classical
  have hweight : supportWeight c H G W = 0 := by
    unfold supportWeight
    apply Finset.sum_eq_zero
    intro F hF
    apply if_neg
    intro hsub
    have hle := Finset.card_le_card hsub.1
    rw [copy_card hF] at hle
    exact (not_le_of_gt hW) hle
  simp [normalizedSupportTerm, supportTerm, hweight]

private theorem average_product_normalizedSupport_eq_zero {r n c m : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (W : Fin m → Finset (Fin n)) (hW : ¬ NoSingleOccurrence W) :
    colorAverage (fun χ : Fin n → Fin c => ∏ j, normalizedSupportTerm H G (W j) χ) = 0 := by
  classical
  unfold NoSingleOccurrence at hW
  push_neg at hW
  obtain ⟨i, v, hv, hunique⟩ := hW
  let f := fun χ : Fin n → Fin c =>
    (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, normalizedSupportTerm H G (W j) χ) *
      (supportWeight c H G (W i) / Real.sqrt (countVariance c H G))
  have hf (χ ψ : Fin n → Fin c) (he : ∀ w, w ≠ v → χ w = ψ w) : f χ = f ψ := by
    unfold f
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    unfold normalizedSupportTerm
    rw [supportTerm_eq_of_eqOn (fun w hw => he w (fun heq =>
      hunique j (Finset.mem_erase.mp hj).1 (heq ▸ hw)))]
  have hprod (χ : Fin n → Fin c) :
      (∏ j, normalizedSupportTerm H G (W j) χ) =
        ∑ b : Fin c, f χ * colorKernel (W i) b χ := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [f, normalizedSupportTerm, supportTerm, Finset.mul_sum, div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [hprod, colorAverage_sum]
  exact Finset.sum_eq_zero fun b _ => colorAverage_mul_kernel_eq_zero hv b f hf

open Classical in
/-- Expand the fourth-moment error over distinct supports, keeping only
tuples in which every vertex occurs at least twice. -/
private theorem martingaleFourthSum_eq_sum_supported {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    martingaleFourthSum c H G =
      ∑ t : Fin n,
        let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
          2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
        ∑ W ∈ (Fintype.piFinset (fun _ : Fin 4 => A)).filter NoSingleOccurrence,
          colorAverage (fun χ : Fin n → Fin c => ∏ j, normalizedSupportTerm H G (W j) χ) := by
  classical
  unfold martingaleFourthSum
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
    2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  have hexpand (χ : Fin n → Fin c) :
      vertexIncrement H G t χ ^ 4 =
        ∑ W ∈ Fintype.piFinset (fun _ : Fin 4 => A), ∏ j, normalizedSupportTerm H G (W j) χ := by
    rw [vertexIncrement_eq_sum_support H G t χ, Finset.sum_div, Finset.sum_pow']
    rfl
  simp only [hexpand, colorAverage_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hW : NoSingleOccurrence W
  · rw [if_pos hW]
  · rw [if_neg hW, average_product_normalizedSupport_eq_zero H G W hW]

private theorem average_even_normalizedCount_le {r n c q : ℕ} (hr : 3 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    colorAverage (fun χ => normalizedCount c H G χ ^ q) ≤
      ∑ d ∈ Finset.range (q * r + 1), (validOverlapPatterns q d).card *
        Real.sqrt (((d + 1 : ℕ) ^ d : ℝ) * (c : ℝ) ^ r) ^ q := by
  classical
  have hr' : 0 < r := by omega
  have hc' : 0 < c := by omega
  obtain ⟨F, hF⟩ := (show ∃ F, F ∈ copies H G from hCopies)
  obtain ⟨a₀, _, _, _, _⟩ := copy_has_two_vertices (by omega) hF
  let K := Real.sqrt ((c : ℝ) ^ r)
  let D := fun W : Finset (Fin n) => K * normalizedSupportNorm c H G W
  have hD (W : Finset (Fin n)) : 0 ≤ D W :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hDsum : (∑ W : Finset (Fin n), D W ^ 2) = (c : ℝ) ^ r := by
    simp only [D, mul_pow, ← Finset.mul_sum, normalizedSupportNorm_sum_sq (by omega : 2 ≤ r)
      hc H G ⟨F, hF⟩, mul_one, K, Real.sq_sqrt (by positivity : 0 ≤ (c : ℝ) ^ r)]
  let valid : Finset (Fin q → Finset (Fin n)) :=
    Finset.univ.filter fun W => (∀ j, (W j).card ≤ r) ∧ NoSingleOccurrence W
  let P := fun (W : Fin q → Finset (Fin n)) (χ : Fin n → Fin c) =>
    ∏ j, normalizedSupportTerm H G (W j) χ
  have hexpand (χ : Fin n → Fin c) :
      normalizedCount c H G χ ^ q = ∑ W : Fin q → Finset (Fin n), P W χ := by
    rw [normalizedCount_eq_sum_normalizedSupport hr' hc', Finset.sum_pow',
      Fintype.piFinset_univ]
  have hzero (W : Fin q → Finset (Fin n)) (hW : W ∉ valid) :
      colorAverage (P W) = 0 := by
    by_cases hsize : ∀ j, (W j).card ≤ r
    · exact average_product_normalizedSupport_eq_zero H G W
        (fun h => hW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsize, h⟩))
    · push_neg at hsize
      obtain ⟨j, hj⟩ := hsize
      have hz (χ : Fin n → Fin c) : P W χ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (normalizedSupportTerm_eq_zero_of_large H G hj χ)
      simp only [colorAverage, hz, Finset.sum_const_zero, zero_div]
  have hPBound (W : Fin q → Finset (Fin n)) (hW : W ∈ valid) :
      colorAverage (P W) ≤ ∏ j, D (W j) := by
    have hsize := (Finset.mem_filter.mp hW).2.1
    have hpoint (χ : Fin n → Fin c) : P W χ ≤ ∏ j, D (W j) := by
      refine (le_abs_self _).trans ?_
      unfold P
      rw [Finset.abs_prod]
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      refine (abs_normalizedSupportTerm_le hc' H G (W j) χ).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ c by omega))
        (hsize j))
    rw [← colorAverage_const (n := n) hc' (∏ j, D (W j))]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpoint χ) (by positivity)
  have hsub : valid ⊆ overlapPatternImages q n r := by
    intro W hW
    have hh := (Finset.mem_filter.mp hW).2
    exact mem_overlapPatternImages W hh.1 hh.2
  calc
    colorAverage (fun χ => normalizedCount c H G χ ^ q) =
        ∑ W : Fin q → Finset (Fin n), colorAverage (P W) := by
      simp only [hexpand, colorAverage_sum]
    _ = ∑ W ∈ valid, colorAverage (P W) := by
      symm
      unfold valid
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro W _
      split_ifs with h
      · rfl
      · exact (hzero W (by simpa [valid] using h)).symm
    _ ≤ ∑ W ∈ valid, ∏ j, D (W j) := Finset.sum_le_sum hPBound
    _ ≤ ∑ W ∈ overlapPatternImages q n r, ∏ j, D (W j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun W _ _ => Finset.prod_nonneg fun j _ => hD (W j))
    _ ≤ _ := by simpa only [hDsum] using sum_overlapPatternImages_weight a₀ D hD

/-- Uniform coloring averages factor over a set of vertices and its complement. -/
private theorem colorAverage_split_mul {n c : ℕ} (hc : 0 < c) (S : Finset (Fin n))
    (f : (S → Fin c) → ℝ) (g : ({v : Fin n // v ∉ S} → Fin c) → ℝ) :
    colorAverage (fun χ => f (fun v : S => χ v.1) * g (fun v : {v // v ∉ S} => χ v.1)) =
      colorAverage (fun χ => f (fun v : S => χ v.1)) *
        colorAverage (fun χ => g (fun v : {v // v ∉ S} => χ v.1)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun v : Fin n => v ∈ S) (fun _ => Fin c)
  let X := S → Fin c
  let Y := {v : Fin n // v ∉ S} → Fin c
  have hsum (F : X × Y → ℝ) :
      (∑ χ : Fin n → Fin c, F (e χ)) = ∑ xy : X × Y, F xy :=
    Equiv.sum_comp e F
  have hcard : (c : ℝ) ^ n = (Fintype.card X : ℝ) * Fintype.card Y := by
    have h := Fintype.card_congr e
    norm_cast
    simpa only [X, Y, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h
  have hX : (Fintype.card X : ℝ) ≠ 0 := by
    letI : Nonempty X := ⟨fun _ => ⟨0, hc⟩⟩
    exact_mod_cast (Fintype.card_ne_zero)
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by
    letI : Nonempty Y := ⟨fun _ => ⟨0, hc⟩⟩
    exact_mod_cast (Fintype.card_ne_zero)
  unfold colorAverage
  change (∑ χ, (fun xy : X × Y => f xy.1 * g xy.2) (e χ)) / (c : ℝ) ^ n =
    ((∑ χ, (fun xy : X × Y => f xy.1) (e χ)) / (c : ℝ) ^ n) *
      ((∑ χ, (fun xy : X × Y => g xy.2) (e χ)) / (c : ℝ) ^ n)
  rw [hsum (fun xy => f xy.1 * g xy.2), hsum (fun xy => f xy.1), hsum (fun xy => g xy.2), hcard]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Finset.sum_mul]
  field_simp [hX, hY]
  <;> ring

/-- Functions depending only on disjoint sets of vertices have zero covariance. -/
private theorem colorAverage_mul_of_disjoint {n c : ℕ} (hc : 0 < c)
    {S T : Finset (Fin n)} (hst : Disjoint S T)
    (f g : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ ψ, (∀ v ∈ S, χ v = ψ v) → f χ = f ψ)
    (hg : ∀ χ ψ, (∀ v ∈ T, χ v = ψ v) → g χ = g ψ) :
    colorAverage (fun χ => f χ * g χ) = colorAverage f * colorAverage g := by
  classical
  let b : Fin c := ⟨0, hc⟩
  let F := fun x : S → Fin c => f (fun v => if h : v ∈ S then x ⟨v, h⟩ else b)
  let G := fun y : {v : Fin n // v ∉ S} → Fin c =>
    g (fun v => if h : v ∈ S then b else y ⟨v, h⟩)
  have hF (χ : Fin n → Fin c) : F (fun v : S => χ v.1) = f χ := by
    apply hf
    intro v hv
    simp [hv]
  have hG (χ : Fin n → Fin c) : G (fun v : {v // v ∉ S} => χ v.1) = g χ := by
    apply hg
    intro v hv
    have hn : v ∉ S := fun h => Finset.disjoint_left.mp hst h hv
    simp [hn]
  simpa only [hF, hG] using colorAverage_split_mul hc S F G

/-- Fixing the color at one vertex leaves the coloring average unchanged
for functions invariant under permutation of the colors. -/
private theorem colorAverage_update_eq_of_color_perm {n c : ℕ} (t : Fin n) (b : Fin c)
    (f : (Fin n → Fin c) → ℝ)
    (hf : ∀ (π : Equiv.Perm (Fin c)) χ, f (π ∘ χ) = f χ) :
    colorAverage (fun χ => f (Function.update χ t b)) = colorAverage f := by
  classical
  let transform := fun (χ : Fin n → Fin c) (v : Fin n) =>
    if v = t then χ v else Equiv.swap (χ t) b (χ v)
  have ht (χ : Fin n → Fin c) : transform χ t = χ t := by simp [transform]
  have hinv : Function.Involutive transform := by
    intro χ
    funext v
    by_cases hv : v = t
    · subst v
      simp only [ht]
    · have h (ψ : Fin n → Fin c) : transform ψ v = Equiv.swap (ψ t) b (ψ v) := by simp [transform, hv]
      rw [h, ht, h]
      simp
  let e := hinv.toPerm transform
  have he (χ : Fin n → Fin c) :
      Function.update (e χ) t b = (Equiv.swap (χ t) b) ∘ χ := by
    funext v
    by_cases hv : v = t
    · subst v
      simp
    · simp [e, transform, hv, Function.update_of_ne]
  unfold colorAverage
  congr 1
  symm
  exact Fintype.sum_equiv e f _ (fun χ => (congrArg f (he χ)).trans (hf _ χ) |>.symm)

/-- Color-permutation invariant functions factor when their vertex sets
have at most one common vertex. -/
private theorem colorAverage_mul_of_inter_subset_singleton {n c : ℕ}
    {S T : Finset (Fin n)} {t : Fin n} (hst : S ∩ T ⊆ {t}) (b : Fin c)
    (f g : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ ψ, (∀ v ∈ S, χ v = ψ v) → f χ = f ψ)
    (hg : ∀ χ ψ, (∀ v ∈ T, χ v = ψ v) → g χ = g ψ)
    (hfp : ∀ (π : Equiv.Perm (Fin c)) χ, f (π ∘ χ) = f χ)
    (hgp : ∀ (π : Equiv.Perm (Fin c)) χ, g (π ∘ χ) = g χ) :
    colorAverage (fun χ => f χ * g χ) = colorAverage f * colorAverage g := by
  classical
  have hdisj : Disjoint (S.erase t) (T.erase t) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    exact hne (Finset.mem_singleton.mp (hst (Finset.mem_inter.mpr ⟨hv, Finset.mem_of_mem_erase hw⟩)))
  have hfix {U : Finset (Fin n)} {k : (Fin n → Fin c) → ℝ}
      (hk : ∀ χ ψ, (∀ v ∈ U, χ v = ψ v) → k χ = k ψ)
      (χ ψ : Fin n → Fin c) (he : ∀ v ∈ U.erase t, χ v = ψ v) :
      k (Function.update χ t b) = k (Function.update ψ t b) := by
    apply hk
    intro v hv
    by_cases h : v = t
    · subst v
      simp
    · simpa only [Function.update_of_ne h] using he v (Finset.mem_erase.mpr ⟨h, hv⟩)
  have hmul := colorAverage_update_eq_of_color_perm t b (fun χ => f χ * g χ)
    (fun π χ => by simp only [hfp, hgp])
  rw [← hmul, colorAverage_mul_of_disjoint (Nat.zero_lt_of_lt b.isLt) hdisj _ _ (hfix hf) (hfix hg),
    colorAverage_update_eq_of_color_perm t b f hfp,
    colorAverage_update_eq_of_color_perm t b g hgp]

/-- Relabeling the colors permutes the summands in a support kernel sum. -/
private theorem normalizedSupportTerm_comp_colorPerm {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (π : Equiv.Perm (Fin c)) (χ : Fin n → Fin c) :
    normalizedSupportTerm H G W (π ∘ χ) = normalizedSupportTerm H G W χ := by
  have h (b : Fin c) : colorKernel W (π b) (π ∘ χ) = colorKernel W b χ := by
    simp only [colorKernel, centeredColor, Function.comp_apply, π.injective.eq_iff]
  have hsum : (∑ b : Fin c, colorKernel W b (π ∘ χ)) =
      ∑ b : Fin c, colorKernel W b χ := by
    rw [← Equiv.sum_comp π (fun b => colorKernel W b (π ∘ χ))]
    simp only [Function.comp_apply, h]
  simp only [normalizedSupportTerm, supportTerm, hsum]

/-- Products on two support unions with at most one shared vertex
have zero covariance. -/
private theorem colorAverage_supportPairs_factor {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (W : Fin 4 → Finset (Fin n))
    (hsmall : ((W 0 ∪ W 1) ∩ (W 2 ∪ W 3)).card < 2) :
    let f := fun χ : Fin n → Fin c =>
      normalizedSupportTerm H G (W 0) χ * normalizedSupportTerm H G (W 1) χ
    let g := fun χ : Fin n → Fin c =>
      normalizedSupportTerm H G (W 2) χ * normalizedSupportTerm H G (W 3) χ
    colorAverage (fun χ => f χ * g χ) = colorAverage f * colorAverage g := by
  dsimp only
  let U := W 0 ∪ W 1
  let V := W 2 ∪ W 3
  let f := fun χ : Fin n → Fin c =>
    normalizedSupportTerm H G (W 0) χ * normalizedSupportTerm H G (W 1) χ
  let g := fun χ : Fin n → Fin c =>
    normalizedSupportTerm H G (W 2) χ * normalizedSupportTerm H G (W 3) χ
  change colorAverage (fun χ => f χ * g χ) = colorAverage f * colorAverage g
  have agree {i j : Fin 4} (χ ψ : Fin n → Fin c)
      (he : ∀ v ∈ W i ∪ W j, χ v = ψ v) :
      normalizedSupportTerm H G (W i) χ * normalizedSupportTerm H G (W j) χ =
        normalizedSupportTerm H G (W i) ψ * normalizedSupportTerm H G (W j) ψ := by
    unfold normalizedSupportTerm
    rw [supportTerm_eq_of_eqOn (fun v hv => he v (Finset.mem_union_left _ hv)),
      supportTerm_eq_of_eqOn (fun v hv => he v (Finset.mem_union_right _ hv))]
  have hf : ∀ χ ψ, (∀ v ∈ U, χ v = ψ v) → f χ = f ψ := agree
  have hg : ∀ χ ψ, (∀ v ∈ V, χ v = ψ v) → g χ = g ψ := agree
  by_cases hn : (U ∩ V).Nonempty
  · obtain ⟨t, ht⟩ := hn
    have hsub : ({t} : Finset (Fin n)) ⊆ U ∩ V :=
      Finset.singleton_subset_iff.mpr ht
    have he : U ∩ V = {t} := (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_singleton]
      exact Nat.le_of_lt_succ hsmall)).symm
    apply colorAverage_mul_of_inter_subset_singleton he.le ⟨0, hc⟩ f g hf hg
    · intro π χ
      simp only [f, normalizedSupportTerm_comp_colorPerm]
    · intro π χ
      simp only [g, normalizedSupportTerm_comp_colorPerm]
  · exact colorAverage_mul_of_disjoint hc
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)) f g hf hg

private theorem normalizedSupportTerm_orthogonal {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) {W U : Finset (Fin n)}
    (hWU : W ≠ U) :
    colorAverage (fun χ : Fin n → Fin c =>
      normalizedSupportTerm H G W χ * normalizedSupportTerm H G U χ) = 0 := by
  let d := Real.sqrt (countVariance c H G)
  have hpoint (χ : Fin n → Fin c) :
      normalizedSupportTerm H G W χ * normalizedSupportTerm H G U χ =
        (supportTerm H G W χ * supportTerm H G U χ) * (d ^ 2)⁻¹ := by
    simp only [normalizedSupportTerm]
    rw [div_mul_div_comm, div_eq_mul_inv, pow_two]
  simp only [hpoint, colorAverage_mul_const, supportTerm_orthogonal H G hWU, zero_mul]

private def supportPairCovariance {r n : ℕ} (c : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Fin 4 → Finset (Fin n)) : ℝ :=
  let X := fun j (χ : Fin n → Fin c) => normalizedSupportTerm H G (W j) χ
  colorAverage (fun χ => (X 0 χ * X 1 χ) * (X 2 χ * X 3 χ)) -
    colorAverage (fun χ => X 0 χ * X 1 χ) * colorAverage (fun χ => X 2 χ * X 3 χ)

private theorem supportPairCovariance_eq_zero_of_small_inter {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Fin 4 → Finset (Fin n))
    (hsmall : ((W 0 ∪ W 1) ∩ (W 2 ∪ W 3)).card < 2) :
    supportPairCovariance c H G W = 0 :=
  sub_eq_zero.mpr (colorAverage_supportPairs_factor hc H G W hsmall)

private theorem supportPairCovariance_eq_zero_of_singleOccurrence {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (W : Fin 4 → Finset (Fin n))
    (hW : ¬ NoSingleOccurrence W) : supportPairCovariance c H G W = 0 := by
  let X := fun j (χ : Fin n → Fin c) => normalizedSupportTerm H G (W j) χ
  have hprod (χ : Fin n → Fin c) :
      (X 0 χ * X 1 χ) * (X 2 χ * X 3 χ) = ∏ j, X j χ := by
    simp only [Fin.prod_univ_four]
    ring
  have hpair : W 0 ≠ W 1 ∨ W 2 ≠ W 3 := by
    by_contra! he
    apply hW
    intro i v hv
    fin_cases i
    · exact ⟨1, by decide, he.1 ▸ hv⟩
    · exact ⟨0, by decide, he.1.symm ▸ hv⟩
    · exact ⟨3, by decide, he.2 ▸ hv⟩
    · exact ⟨2, by decide, he.2.symm ▸ hv⟩
  change colorAverage (fun χ => (X 0 χ * X 1 χ) * (X 2 χ * X 3 χ)) -
    colorAverage (fun χ => X 0 χ * X 1 χ) * colorAverage (fun χ => X 2 χ * X 3 χ) = 0
  simp only [hprod, show colorAverage (fun χ => ∏ j, X j χ) = 0 from
    average_product_normalizedSupport_eq_zero H G W hW]
  rcases hpair with h | h
  · rw [show colorAverage (fun χ => X 0 χ * X 1 χ) = 0 from
      normalizedSupportTerm_orthogonal H G h, zero_mul, sub_zero]
  · rw [show colorAverage (fun χ => X 2 χ * X 3 χ) = 0 from
      normalizedSupportTerm_orthogonal H G h, mul_zero, sub_zero]

private theorem abs_colorAverage_le_of_pointwise {n c : ℕ} (hc : 0 < c)
    (f : (Fin n → Fin c) → ℝ) {M : ℝ} (h : ∀ χ, |f χ| ≤ M) :
    |colorAverage f| ≤ M := by
  rw [← colorAverage_const (n := n) hc M]
  unfold colorAverage
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) ^ n)]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun χ _ => h χ)) (by positivity)

private theorem supportPairCovariance_le_multiplicities {r n c : ℕ} (hc : 2 ≤ c)
    (hr : 2 ≤ r) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) (W : Fin 4 → Finset (Fin n)) :
    supportPairCovariance c H G W ≤
      (2 * ((c : ℝ) / Real.sqrt (countVariance c H G)) ^ 4) *
        ∏ j : Fin 4, (supportMultiplicity (copies H G) Prod.fst (W j) : ℝ) := by
  let s := Real.sqrt (countVariance c H G)
  let K := (c : ℝ) / s
  let D := fun j : Fin 4 => (supportMultiplicity (copies H G) Prod.fst (W j) : ℝ)
  let X := fun j (χ : Fin n → Fin c) => normalizedSupportTerm H G (W j) χ
  have hs : 0 < s := Real.sqrt_pos.2 (countVariance_pos hr hc H G hCopies)
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hs.le
  have hx (i : Fin 4) (χ : Fin n → Fin c) : |X i χ| ≤ K * D i := by
    rw [show X i χ = supportTerm H G (W i) χ / s from rfl, abs_div, abs_of_nonneg hs.le]
    exact (div_le_div_of_nonneg_right
      (abs_supportTerm_le_multiplicity (show 0 < c by omega) H G (W i) χ) hs.le).trans_eq
        (by dsimp [K, D]; ring)
  have hp (i j : Fin 4) (χ : Fin n → Fin c) :
      |X i χ * X j χ| ≤ (K * D i) * (K * D j) := by
    rw [abs_mul]
    exact mul_le_mul (hx i χ) (hx j χ) (abs_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _))
  have hm (i j : Fin 4) : |colorAverage (fun χ => X i χ * X j χ)| ≤
      (K * D i) * (K * D j) := abs_colorAverage_le_of_pointwise (by omega) _ (hp i j)
  have hn (i j : Fin 4) : 0 ≤ (K * D i) * (K * D j) :=
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (mul_nonneg hK (Nat.cast_nonneg _))
  let M := ((K * D 0) * (K * D 1)) * ((K * D 2) * (K * D 3))
  have h4 : |colorAverage (fun χ => (X 0 χ * X 1 χ) * (X 2 χ * X 3 χ))| ≤ M := by
    apply abs_colorAverage_le_of_pointwise (by omega)
    intro χ
    rw [abs_mul]
    exact mul_le_mul (hp 0 1 χ) (hp 2 3 χ) (abs_nonneg _) (hn 0 1)
  have h22 : |colorAverage (fun χ => X 0 χ * X 1 χ) *
      colorAverage (fun χ => X 2 χ * X 3 χ)| ≤ M := by
    rw [abs_mul]
    exact mul_le_mul (hm 0 1) (hm 2 3) (abs_nonneg _) (hn 0 1)
  calc
    supportPairCovariance c H G W ≤ M + M := by
      unfold supportPairCovariance
      exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add h4 h22))
    _ = _ := by
      change M + M = (2 * K ^ 4) * ∏ j : Fin 4, D j
      simp only [M, Fin.prod_univ_four]
      ring

private theorem colorAverage_sub {n c : ℕ} (f g : (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => f χ - g χ) = colorAverage f - colorAverage g := by
  simp only [colorAverage, Finset.sum_sub_distrib, sub_div]

private def monoOn {n c : ℕ} (S : Finset (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  if ∀ u ∈ S, ∀ v ∈ S, χ u = χ v then 1 else 0

private theorem monoOn_union_eq_mul_of_inter {n c : ℕ}
    {S T : Finset (Fin n)} (h : (S ∩ T).Nonempty) (χ : Fin n → Fin c) :
    monoOn (S ∪ T) χ = monoOn S χ * monoOn T χ := by
  classical
  obtain ⟨z, hz⟩ := h
  have hzS := (Finset.mem_inter.mp hz).1
  have hzT := (Finset.mem_inter.mp hz).2
  let P := fun U : Finset (Fin n) => ∀ u ∈ U, ∀ v ∈ U, χ u = χ v
  have hunion : P (S ∪ T) ↔ P S ∧ P T := by
    constructor
    · intro hx
      exact ⟨fun u hu v hv => hx u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv),
        fun u hu v hv => hx u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)⟩
    · rintro ⟨hS, hT⟩ u hu v hv
      have hall (w : Fin n) (hw : w ∈ S ∪ T) : χ w = χ z := by
        rcases Finset.mem_union.mp hw with hs | ht
        · exact hS w hs z hzS
        · exact hT w ht z hzT
      exact (hall u hu).trans (hall v hv).symm
  change (if P (S ∪ T) then 1 else 0) =
    (if P S then (1 : ℝ) else 0) * (if P T then 1 else 0)
  simp only [hunion]
  by_cases hS : P S <;> by_cases hT : P T <;> simp [hS, hT]

private theorem colorAverage_centered_product {n c : ℕ} (hc : 0 < c)
    (f g : (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => (f χ - colorAverage f) * (g χ - colorAverage g)) =
      colorAverage (fun χ => f χ * g χ) - colorAverage f * colorAverage g := by
  have hpoint (χ : Fin n → Fin c) :
      (f χ - colorAverage f) * (g χ - colorAverage g) =
        f χ * g χ - f χ * colorAverage g - g χ * colorAverage f +
          colorAverage f * colorAverage g := by ring
  have hadd (u v : (Fin n → Fin c) → ℝ) :
      colorAverage (fun χ => u χ + v χ) = colorAverage u + colorAverage v := by
    simp only [colorAverage, Finset.sum_add_distrib, add_div]
  simp only [hpoint, hadd, colorAverage_sub, colorAverage_mul_const, colorAverage_const hc]
  ring

/-- Uniform coloring averages factor over a vertex set and its complement. -/
private theorem colorAverage_complement_product {n c : ℕ} (hc : 0 < c)
    (S : Finset (Fin n)) (f : (S → Fin c) → ℝ)
    (g : ({v : Fin n // v ∉ S} → Fin c) → ℝ) :
    colorAverage (fun χ => f (fun v : S => χ v.1) *
      g (fun v : {w : Fin n // w ∉ S} => χ v.1)) =
      colorAverage (fun χ => f (fun v : S => χ v.1)) *
        colorAverage (fun χ => g (fun v : {w : Fin n // w ∉ S} => χ v.1)) := by
  classical
  let A := S → Fin c
  let B := {v : Fin n // v ∉ S} → Fin c
  let e : (Fin n → Fin c) ≃ A × B :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Fin c)
  have hcard : (c : ℝ) ^ n = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    norm_cast
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_congr e
  have hne : (c : ℝ) ^ n ≠ 0 := (pow_pos (by exact_mod_cast hc) _).ne'
  unfold colorAverage
  have hp : (∑ χ : Fin n → Fin c, f (fun v : S => χ v.1) *
      g (fun v : {w : Fin n // w ∉ S} => χ v.1)) = (∑ x : A, f x) * (∑ y : B, g y) := by
    calc
      _ = ∑ p : A × B, f p.1 * g p.2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul]; simp only [Finset.mul_sum]
  have hF : (∑ χ : Fin n → Fin c, f (fun v : S => χ v.1)) =
      (∑ x : A, f x) * (Fintype.card B : ℝ) := by
    calc
      _ = ∑ p : A × B, f p.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
  have hG : (∑ χ : Fin n → Fin c, g (fun v : {w : Fin n // w ∉ S} => χ v.1)) =
      (Fintype.card A : ℝ) * (∑ y : B, g y) := by
    calc
      _ = ∑ p : A × B, g p.2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type_right, Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hp, hF, hG]
  field_simp [hne]
  rw [hcard]
  ring

/-- Disjoint sets have independent monochromatic indicators. -/
private theorem monoCovariance_of_disjoint {n c : ℕ} (hc : 0 < c)
    {S T : Finset (Fin n)} (h : Disjoint S T) :
    colorAverage (fun χ : Fin n → Fin c =>
      (monoOn S χ - colorAverage (monoOn (c := c) S)) *
      (monoOn T χ - colorAverage (monoOn (c := c) T))) = 0 := by
  classical
  have hT (v : T) : v.1 ∉ S := fun hs => Finset.disjoint_left.mp h hs v.2
  let f : (S → Fin c) → ℝ := fun x => if ∀ u v, x u = x v then 1 else 0
  let g : ({v : Fin n // v ∉ S} → Fin c) → ℝ :=
    fun y => if ∀ u v : T, y ⟨u.1, hT u⟩ = y ⟨v.1, hT v⟩ then 1 else 0
  have hf (χ : Fin n → Fin c) : f (fun v : S => χ v.1) = monoOn S χ := by
    simp only [f, monoOn, Subtype.forall]
  have hg (χ : Fin n → Fin c) :
      g (fun v : {w : Fin n // w ∉ S} => χ v.1) = monoOn T χ := by
    simp only [g, monoOn, Subtype.forall]
  have hp := colorAverage_complement_product hc S f g
  simp only [hf, hg] at hp
  rw [colorAverage_centered_product hc, hp, sub_self]

/-- For intersecting copies, the covariance is the probability that their
union is monochromatic minus the product of the individual probabilities. -/
private theorem monoCovariance_of_inter {n c : ℕ} (hc : 0 < c)
    {S T : Finset (Fin n)} (h : (S ∩ T).Nonempty) :
    colorAverage (fun χ : Fin n → Fin c =>
      (monoOn S χ - colorAverage (monoOn (c := c) S)) *
      (monoOn T χ - colorAverage (monoOn (c := c) T))) =
      (c : ℝ) * (1 / (c : ℝ)) ^ (S ∪ T).card -
        ((c : ℝ) * (1 / (c : ℝ)) ^ S.card) * ((c : ℝ) * (1 / (c : ℝ)) ^ T.card) := by
  have hS : S.Nonempty := h.mono (fun _ hu => (Finset.mem_inter.mp hu).1)
  have hT : T.Nonempty := h.mono (fun _ hu => (Finset.mem_inter.mp hu).2)
  have hU : (S ∪ T).Nonempty := hS.mono (fun _ hu => Finset.mem_union_left _ hu)
  have hprod : (fun χ : Fin n → Fin c => monoOn S χ * monoOn T χ) =
      monoOn (S ∪ T) := funext fun χ => (monoOn_union_eq_mul_of_inter h χ).symm
  have hμS : colorAverage (monoOn (c := c) S) = (c : ℝ) * (1 / (c : ℝ)) ^ S.card :=
    colorAverage_monoIndicator hS hc
  have hμT : colorAverage (monoOn (c := c) T) = (c : ℝ) * (1 / (c : ℝ)) ^ T.card :=
    colorAverage_monoIndicator hT hc
  have hμU : colorAverage (monoOn (c := c) (S ∪ T)) =
      (c : ℝ) * (1 / (c : ℝ)) ^ (S ∪ T).card := colorAverage_monoIndicator hU hc
  rw [colorAverage_centered_product hc, hprod, hμS, hμT, hμU]

/-- Exactly one shared vertex gives zero covariance. -/
private theorem monoCovariance_of_inter_card_one {n c : ℕ} (hc : 0 < c)
    {S T : Finset (Fin n)} (h : (S ∩ T).card = 1) :
    colorAverage (fun χ : Fin n → Fin c =>
      (monoOn S χ - colorAverage (monoOn (c := c) S)) *
      (monoOn T χ - colorAverage (monoOn (c := c) T))) = 0 := by
  have hne : (S ∩ T).Nonempty := Finset.card_pos.mp (by omega)
  have hcR : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc)
  have hcards : (S ∪ T).card + 1 = S.card + T.card := by
    simpa only [h] using Finset.card_union_add_card_inter S T
  rw [monoCovariance_of_inter hc hne, mul_mul_mul_comm, ← pow_add, ← hcards, pow_succ]
  field_simp [hcR] <;> ring

private def centeredMono {n c : ℕ} (S : Finset (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  monoOn S χ - colorAverage (monoOn (c := c) S)

private theorem countVariance_eq_sum_copyCovariance {r n c : ℕ} (hr : 0 < r)
    (hc : 0 < c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    countVariance c H G =
      ∑ F ∈ copies H G, ∑ Q ∈ copies H G,
        colorAverage (fun χ : Fin n → Fin c => centeredMono F.1 χ * centeredMono Q.1 χ) := by
  classical
  have hsum (χ : Fin n → Fin c) :
      monochromaticCount H G χ - colorAverage (monochromaticCount (c := c) H G) =
        ∑ F ∈ copies H G, centeredMono F.1 χ := by
    rw [show monochromaticCount (c := c) H G = _ from funext (monochromaticCount_eq_sum H G),
      colorAverage_sum]
    simp only [centeredMono, monoOn, copyMonoIndicator, Finset.sum_sub_distrib]
    rfl
  unfold countVariance
  simp only [hsum, pow_two, Finset.sum_mul, Finset.mul_sum, colorAverage_sum]
  exact Finset.sum_comm

private theorem centeredMono_covariance_zero_of_small_inter {n c : ℕ}
    (hc : 0 < c) {S T : Finset (Fin n)} (h : (S ∩ T).card < 2) :
    colorAverage (fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ) = 0 := by
  by_cases hz : (S ∩ T).card = 0
  · exact monoCovariance_of_disjoint hc (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hz))
  · exact monoCovariance_of_inter_card_one hc (by omega)

/-- Only pairs of copies overlapping in at least two vertices contribute
to the variance of the monochromatic count. -/
private theorem countVariance_eq_sum_overlappingCopyPairs {r n c : ℕ} (hr : 0 < r)
    (hc : 0 < c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    countVariance c H G =
      ∑ F ∈ copies H G, ∑ Q ∈ (copies H G).filter (fun Q => 2 ≤ (F.1 ∩ Q.1).card),
        colorAverage (fun χ : Fin n → Fin c => centeredMono F.1 χ * centeredMono Q.1 χ) := by
  classical
  rw [countVariance_eq_sum_copyCovariance hr hc]
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  split_ifs with h
  · rfl
  · exact centeredMono_covariance_zero_of_small_inter hc (by omega)

private def overlappingCopyPairs {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : Finset (Copy n × Copy n) :=
  ((copies H G) ×ˢ (copies H G)).filter fun p => 2 ≤ (p.1.1 ∩ p.2.1).card

private def pairJoin {n : ℕ} (P : Copy n × Copy n) : Copy n :=
  (P.1.1 ∪ P.2.1, P.1.2 ∪ P.2.2)

private theorem pairJoin_eq_join {n : ℕ} (F : Fin 2 → Copy n) :
    pairJoin (F 0, F 1) = join F := by
  classical
  apply Prod.ext
  · ext v
    simp only [pairJoin, join, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, h⟩
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
  · ext e
    simp only [pairJoin, join, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, h⟩
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h

private theorem card_inter_ge_two_iff {n : ℕ} (F : Fin 2 → Copy n) :
    2 ≤ ((F 0).1 ∩ (F 1).1).card ↔ IsTwoSharedTuple F := by
  classical
  change 1 < ((F 0).1 ∩ (F 1).1).card ↔ IsTwoSharedTuple F
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨u, v, huv, ?_⟩
    intro i
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · exact ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1⟩
    · exact ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2⟩
  · rintro ⟨u, v, huv, h⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨(h 0).1, (h 1).1⟩,
      v, Finset.mem_inter.mpr ⟨(h 0).2, (h 1).2⟩, huv⟩

private theorem twoSharedJoinCopies_eq_image_pairs {r n : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    joinCopies H G (IsTwoSharedTuple (k := 2)) = (overlappingCopyPairs H G).image pairJoin := by
  classical
  ext Q
  constructor
  · intro hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hf, hshared⟩ := (Finset.mem_filter.mp hF).2
    exact Finset.mem_image.mpr ⟨(F 0, F 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hf 0, hf 1⟩, (card_inter_ge_two_iff F).2 hshared⟩,
      pairJoin_eq_join F⟩
  · intro hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hp, hshared⟩ := Finset.mem_filter.mp hP
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    let F : Fin 2 → Copy n := fun i => if i = 0 then P.1 else P.2
    have hF₀ : F 0 = P.1 := by simp [F]
    have hF₁ : F 1 = P.2 := by simp [F]
    refine Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · constructor
      · intro i
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
        · simpa only [hF₀] using h₁
        · simpa only [hF₁] using h₂
      · apply (card_inter_ge_two_iff F).1
        simpa only [hF₀, hF₁] using hshared
    · simpa only [hF₀, hF₁, Prod.mk.eta] using (pairJoin_eq_join F).symm

/-- Each ordered pair with at least two shared vertices contributes a
uniformly positive amount, at fixed pattern order and palette size. -/
private theorem monoCovariance_lower_of_inter_card_ge_two {n c r : ℕ} (hc : 2 ≤ c)
    {S T : Finset (Fin n)} (hS : S.card = r) (hT : T.card = r)
    (h : 2 ≤ (S ∩ T).card) :
    ((c : ℝ) - 1) * (1 / (c : ℝ)) ^ (2 * r - 2) ≤
      colorAverage (fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ) := by
  have hne : (S ∩ T).Nonempty := Finset.card_pos.mp (by omega)
  have hr : 2 ≤ r := (h.trans (Finset.card_le_card (fun _ hv => (Finset.mem_inter.mp hv).1))).trans_eq hS
  have hC : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hbase : 1 / (c : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hC).2
    simpa using (show (1 : ℝ) ≤ c by exact_mod_cast (show 1 ≤ c by omega))
  have hu : (S ∪ T).card ≤ 2 * r - 2 := by
    have hz := Finset.card_union_add_card_inter S T
    omega
  have hpow : (1 / (c : ℝ)) ^ (2 * r - 2) ≤ (1 / (c : ℝ)) ^ (S ∪ T).card :=
    pow_le_pow_of_le_one (by positivity) hbase hu
  have hprod : ((c : ℝ) * (1 / (c : ℝ)) ^ r) * ((c : ℝ) * (1 / (c : ℝ)) ^ r) =
      (1 / (c : ℝ)) ^ (2 * r - 2) := by
    rw [mul_mul_mul_comm, ← pow_add, show r + r = 2 * r - 2 + 2 by omega, pow_add]
    field_simp [hC.ne'] <;> ring
  unfold centeredMono
  rw [monoCovariance_of_inter (by omega) hne, hS, hT, hprod]
  nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]

private theorem countVariance_lower_twoShared {r n c : ℕ} (hr : 3 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    ((c : ℝ) - 1) * (1 / (c : ℝ)) ^ (2 * r - 2) *
      twoSharedJoinCount 2 H G ≤ countVariance c H G := by
  classical
  let L := ((c : ℝ) - 1) * (1 / (c : ℝ)) ^ (2 * r - 2)
  have hL : 0 ≤ L := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ c by omega))) (by positivity)
  rw [countVariance_eq_sum_overlappingCopyPairs (by omega) (by omega)]
  calc
    L * twoSharedJoinCount 2 H G ≤ L * (overlappingCopyPairs H G).card := by
      apply mul_le_mul_of_nonneg_left _ hL
      unfold twoSharedJoinCount
      rw [twoSharedJoinCopies_eq_image_pairs]
      exact_mod_cast Finset.card_image_le
    _ = ∑ F ∈ copies H G, ∑ Q ∈ (copies H G).filter (fun Q => 2 ≤ (F.1 ∩ Q.1).card), L := by
      rw [mul_comm L, ← nsmul_eq_mul, ← Finset.sum_const]
      simp only [overlappingCopyPairs, Finset.sum_filter, Finset.sum_product]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro F hF
      apply Finset.sum_le_sum
      intro Q hQ
      obtain ⟨hQ', hrel⟩ := Finset.mem_filter.mp hQ
      exact monoCovariance_lower_of_inter_card_ge_two hc (copy_card hF) (copy_card hQ') hrel

private theorem copy_edges_subset {r n : ℕ}
    {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin n)} {F : Copy n}
    (hF : F ∈ copies H G) : F.2 ⊆ F.1 ×ˢ F.1 := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hF
  intro e he
  obtain ⟨uv, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨uv.1, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨uv.2, Finset.mem_univ _, rfl⟩⟩

/-- The number of ordered copy families realizing one join is bounded in
terms of the pattern order and the number of copies. -/
private theorem card_join_family_fiber_le {r n k : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (Q : Copy n) (A : Finset (Fin k → Copy n))
    (hA : ∀ F ∈ A, ∀ i, F i ∈ copies H G) :
    (A.filter (fun F => join F = Q)).card ≤
      (2 ^ (k * r) * 2 ^ (k * r ^ 2)) ^ k := by
  classical
  let fiber := A.filter (fun F => join F = Q)
  change fiber.card ≤ _
  by_cases h : fiber.Nonempty
  · obtain ⟨F, hF⟩ := h
    obtain ⟨hFA, hFQ⟩ := Finset.mem_filter.mp hF
    have hV : Q.1.card ≤ k * r := by
      rw [← hFQ]
      change (Finset.univ.biUnion (fun i : Fin k => (F i).1)).card ≤ _
      refine Finset.card_biUnion_le.trans_eq ?_
      simp only [fun i => copy_card (hA F hFA i)]
      simp
    have hE : Q.2.card ≤ k * r ^ 2 := by
      rw [← hFQ]
      change (Finset.univ.biUnion (fun i : Fin k => (F i).2)).card ≤ _
      refine Finset.card_biUnion_le.trans ?_
      have hcard (i : Fin k) : (F i).2.card ≤ r ^ 2 := by
        simpa only [Finset.card_product, copy_card (hA F hFA i), pow_two] using
          Finset.card_le_card (copy_edges_subset (hA F hFA i))
      exact (Finset.sum_le_sum fun i _ => hcard i).trans_eq (by simp)
    let B := Q.1.powerset ×ˢ Q.2.powerset
    have hsub : fiber ⊆ Fintype.piFinset (fun _ : Fin k => B) := by
      intro J hJ
      have hj := (Finset.mem_filter.mp hJ).2
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro x hx
        rw [← hj]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      · apply Finset.mem_powerset.mpr
        intro x hx
        rw [← hj]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      B, Finset.card_product, Finset.card_powerset]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hV) (Nat.pow_le_pow_right (by decide) hE)) k
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- A family of copy tuples is at most the size of its join image times
the maximum number of tuples realizing one join. -/
private theorem card_copy_families_le_join_image {r n k : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (A : Finset (Fin k → Copy n))
    (hA : ∀ F ∈ A, ∀ i, F i ∈ copies H G) :
    A.card ≤ (A.image join).card * (2 ^ (k * r) * 2 ^ (k * r ^ 2)) ^ k := by
  classical
  let M := (2 ^ (k * r) * 2 ^ (k * r ^ 2)) ^ k
  have hmaps : ∀ F ∈ A, join F ∈ A.image join := fun _ hF => Finset.mem_image_of_mem _ hF
  have hsum : (∑ Q ∈ A.image join, (A.filter (fun F => join F = Q)).card) = A.card := by
    simpa only [← Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ)))
  calc
    A.card = ∑ Q ∈ A.image join, (A.filter (fun F => join F = Q)).card := hsum.symm
    _ ≤ ∑ _Q ∈ A.image join, M :=
      Finset.sum_le_sum fun Q _ => card_join_family_fiber_le H G Q A hA
    _ = _ := by simp [M]

/-- Count marked good copy tuples when their supports determine the marks. -/
private theorem card_marked_good_families_le {r n : ℕ} {α : Type*} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n))
    (A : Finset (α × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n)))))
    (hA : ∀ z ∈ A, IsGoodTuple r z.2.1 ∧
      ∀ i, z.2.1 i ∈ copies H G ∧ z.2.2 i ⊆ (z.2.1 i).1)
    (hunique : (A : Set (α × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n))))).InjOn Prod.snd) :
    A.card ≤ (joinCopies H G (IsGoodTuple r)).card *
      (2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 := by
  classical
  let B := (Finset.univ : Finset (Fin 4 → Copy n)).filter
    (fun F => (∀ i, F i ∈ copies H G) ∧ IsGoodTuple r F)
  let S := fun F : Fin 4 → Copy n => Fintype.piFinset (fun i => (F i).1.powerset)
  have hinj : A.card ≤ (B.sigma S).card := by
    apply Finset.card_le_card_of_injOn (fun z => ⟨z.2.1, z.2.2⟩)
    · intro z hz
      obtain ⟨hg, hf⟩ := hA z hz
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => (hf i).1, hg⟩,
        Fintype.mem_piFinset.mpr (fun i => Finset.mem_powerset.mpr (hf i).2)⟩
    · intro x hx y hy he
      apply hunique hx hy
      exact congrArg (fun z : Σ _ : (Fin 4 → Copy n), Fin 4 → Finset (Fin n) => (z.1, z.2)) he
  have hS (F : Fin 4 → Copy n) (hF : F ∈ B) : (S F).card = (2 ^ r) ^ 4 := by
    have hi (i : Fin 4) : (F i).1.card = r := copy_card ((Finset.mem_filter.mp hF).2.1 i)
    simp only [S, Fintype.card_piFinset, Finset.card_powerset, hi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hB : B.card ≤ (joinCopies H G (IsGoodTuple r)).card *
      (2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 :=
    card_copy_families_le_join_image H G B (fun F hF => (Finset.mem_filter.mp hF).2.1)
  refine hinj.trans ?_
  rw [Finset.card_sigma]
  calc
    (∑ F ∈ B, (S F).card) = ∑ _F ∈ B, (2 ^ r) ^ 4 := Finset.sum_congr rfl hS
    _ = B.card * (2 ^ r) ^ 4 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hB

/-- Marking one support per copy and a common maximum costs at most
`(2^r)^4` choices per ordered good copy tuple. -/
private theorem card_supported_good_families_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n))
    (A : Finset (Fin n × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n)))))
    (hA : ∀ z ∈ A, IsGoodTuple r z.2.1 ∧
      ∀ i, z.2.1 i ∈ copies H G ∧ z.2.2 i ⊆ (z.2.1 i).1 ∧
        (z.2.2 i).max = (z.1 : WithBot (Fin n))) :
    A.card ≤ (joinCopies H G (IsGoodTuple r)).card *
      (2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 := by
  refine card_marked_good_families_le H G A (fun z hz => ?_) ?_
  · obtain ⟨hg, h⟩ := hA z hz
    exact ⟨hg, fun i => ⟨(h i).1, (h i).2.1⟩⟩
  · rintro ⟨t, F, W⟩ hx ⟨u, G', U⟩ hy h
    change (F, W) = (G', U) at h
    cases h
    have ht := (hA _ hx).2 0 |>.2.2
    have hu := (hA _ hy).2 0 |>.2.2
    have htu : t = u := WithBot.coe_injective (ht.symm.trans hu)
    subst u
    rfl

/-- For off-diagonal terms the first and third supports determine both marks. -/
private theorem card_supported_good_offDiagonal_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n))
    (A : Finset ((Fin n × Fin n) × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n)))))
    (hA : ∀ z ∈ A, IsGoodTuple r z.2.1 ∧
      (∀ i, z.2.1 i ∈ copies H G ∧ z.2.2 i ⊆ (z.2.1 i).1) ∧
      (z.2.2 0).max = (z.1.1 : WithBot (Fin n)) ∧
      (z.2.2 2).max = (z.1.2 : WithBot (Fin n))) :
    A.card ≤ (joinCopies H G (IsGoodTuple r)).card *
      (2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 := by
  refine card_marked_good_families_le H G A (fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩) ?_
  rintro ⟨⟨t, u⟩, F, W⟩ hx ⟨⟨t', u'⟩, G', U⟩ hy h
  change (F, W) = (G', U) at h
  cases h
  have ht : t = t' := WithBot.coe_injective ((hA _ hx).2.2.1.symm.trans (hA _ hy).2.2.1)
  have hu : u = u' := WithBot.coe_injective ((hA _ hx).2.2.2.symm.trans (hA _ hy).2.2.2)
  subst t'
  subst u'
  rfl

/-- In an exceptional tuple, each of the two supports is selected twice. -/
private theorem card_copyFamilies_of_repeated_support {r n : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (W : Fin 4 → Finset (Fin n)) (π : Equiv.Perm (Fin 4))
    (h01 : W (π 0) = W (π 1)) (h23 : W (π 2) = W (π 3)) :
    (Fintype.piFinset (fun i : Fin 4 => (copies H G).filter
      (fun F => W i ⊆ F.1))).card =
      supportMultiplicity (copies H G) Prod.fst (W (π 0)) ^ 2 *
        supportMultiplicity (copies H G) Prod.fst (W (π 2)) ^ 2 := by
  classical
  rw [Fintype.card_piFinset]
  change (∏ i, supportMultiplicity (copies H G) Prod.fst (W i)) = _
  rw [← Equiv.prod_comp π (fun i => supportMultiplicity (copies H G) Prod.fst (W i)),
    Fin.prod_univ_four, ← h01, ← h23, pow_two, pow_two]
  simp only [mul_left_comm, mul_assoc, mul_comm]

/-- With a prescribed pairing, the marked exceptional families at one vertex
are bounded by the singleton-intersection sum at that vertex. -/
private theorem card_supported_exceptional_at {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (t : Fin n) (π : Equiv.Perm (Fin 4))
    (A : Finset ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n))))
    (hA : ∀ z ∈ A,
      (∀ i, z.1 i ∈ copies H G ∧ z.2 i ⊆ (z.1 i).1 ∧
        2 ≤ (z.2 i).card ∧ (z.2 i).max = (t : WithBot (Fin n))) ∧
      z.2 (π 0) = z.2 (π 1) ∧ z.2 (π 2) = z.2 (π 3) ∧
      z.2 (π 0) ∩ z.2 (π 2) = {t}) :
    let S := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
    A.card ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ∩ p.2 = {t}),
      supportMultiplicity (copies H G) Prod.fst p.1 ^ 2 *
        supportMultiplicity (copies H G) Prod.fst p.2 ^ 2 := by
  classical
  dsimp only
  let S := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let P := (S ×ˢ S).filter (fun p => p.1 ∩ p.2 = {t})
  let W := fun (p : Finset (Fin n) × Finset (Fin n)) (i : Fin 4) =>
    if π.symm i = 0 ∨ π.symm i = 1 then p.1 else p.2
  let B := fun p => Fintype.piFinset (fun i : Fin 4 =>
    (copies H G).filter (fun F => W p i ⊆ F.1))
  let p := fun z : (Fin 4 → Copy n) × (Fin 4 → Finset (Fin n)) => (z.2 (π 0), z.2 (π 2))
  have hW (z : (Fin 4 → Copy n) × (Fin 4 → Finset (Fin n))) (hz : z ∈ A) :
      W (p z) = z.2 := by
    obtain ⟨_, h01, h23, _⟩ := hA z hz
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    fin_cases j <;> simp [W, p, h01, h23]
  have hinj : A.card ≤ (P.sigma B).card := by
    apply Finset.card_le_card_of_injOn (fun z => ⟨p z, z.1⟩)
    · intro z hz
      obtain ⟨h, _, _, hinter⟩ := hA z hz
      refine Finset.mem_sigma.mpr ⟨?_, Fintype.mem_piFinset.mpr ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (π 0)).2.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (π 2)).2.2⟩⟩, hinter⟩
      · intro i
        exact Finset.mem_filter.mpr ⟨(h i).1, by rw [hW z hz]; exact (h i).2.1⟩
    · intro x hx y hy he
      have hpair : (p x, x.1) = (p y, y.1) :=
        congrArg (fun z : Σ _ : Finset (Fin n) × Finset (Fin n), Fin 4 → Copy n =>
          (z.1, z.2)) he
      exact Prod.ext (congrArg Prod.snd hpair)
        ((hW x hx).symm.trans ((congrArg W (congrArg Prod.fst hpair)).trans (hW y hy)))
  refine hinj.trans_eq ?_
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  simpa [B, W] using card_copyFamilies_of_repeated_support H G (W q) π
    (by simp [W]) (by simp [W])

/-- The power of the copy multiplicity of a fixed vertex pair counts ordered
families with that pair in common. Bound it by the number of distinct joins. -/
private theorem fixedPair_multiplicity_pow_le {r n : ℕ} (k : ℕ)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    supportMultiplicity (copies H G) Prod.fst ({u, v} : Finset (Fin n)) ^ k ≤
      (joinCopies H G (IsTwoSharedTuple (k := k))).card *
        (2 ^ (k * r) * 2 ^ (k * r ^ 2)) ^ k := by
  classical
  let I := (copies H G).filter (fun F => ({u, v} : Finset (Fin n)) ⊆ F.1)
  let A := Fintype.piFinset (fun _ : Fin k => I)
  let T := joinCopies H G (IsTwoSharedTuple (k := k))
  let M := (2 ^ (k * r) * 2 ^ (k * r ^ 2)) ^ k
  have hA (F : Fin k → Copy n) (hF : F ∈ A) (i : Fin k) :
      F i ∈ copies H G ∧ ({u, v} : Finset (Fin n)) ⊆ (F i).1 :=
    Finset.mem_filter.mp (Fintype.mem_piFinset.mp hF i)
  have hmaps : ∀ F ∈ A, join F ∈ T := by
    intro F hF
    refine Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine ⟨fun i => (hA F hF i).1, u, v, huv, fun i => ⟨?_, ?_⟩⟩
    · exact (hA F hF i).2 (by simp)
    · exact (hA F hF i).2 (by simp)
  have hfibers : (∑ Q ∈ T, (A.filter (fun F => join F = Q)).card) = A.card := by
    simpa only [← Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ)))
  have hcard : A.card = I.card ^ k := by
    simp only [A, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change I.card ^ k ≤ T.card * M
  rw [← hcard, ← hfibers]
  calc
    (∑ Q ∈ T, (A.filter (fun F => join F = Q)).card) ≤ ∑ _Q ∈ T, M :=
      Finset.sum_le_sum (fun Q _ =>
        card_join_family_fiber_le H G Q A (fun F hF i => (hA F hF i).1))
    _ = _ := by simp

/-- The weight of two distinct vertices is the squared number of copies
containing both. The diagonal is zero. -/
private noncomputable def copyPairWeight {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (a b : Fin n) : ℝ :=
  if a = b then 0 else
    (supportMultiplicity (copies H G) Prod.fst ({a, b} : Finset (Fin n)) : ℝ) ^ 2

private theorem copyPairWeight_nonneg {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (a b : Fin n) : 0 ≤ copyPairWeight H G a b := by
  unfold copyPairWeight
  split <;> positivity

private theorem copyPairWeight_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (a b : Fin n) :
    copyPairWeight H G a b ≤
      Real.sqrt (((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ) * twoSharedJoinCount 4 H G) := by
  unfold copyPairWeight
  split
  · exact Real.sqrt_nonneg _
  · rename_i hab
    let D : ℝ := supportMultiplicity (copies H G) Prod.fst ({a, b} : Finset (Fin n))
    have hD : D ^ 4 ≤
        ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ) * twoSharedJoinCount 4 H G := by
      rw [mul_comm]
      unfold twoSharedJoinCount D
      exact_mod_cast fixedPair_multiplicity_pow_le 4 H G hab
    change D ^ 2 ≤ _
    calc
      D ^ 2 = Real.sqrt ((D ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg D)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hD)

/-- A support and its image under a relabeling are contained in equally many copies. -/
private theorem supportMultiplicity_comap {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (W : Finset (Fin n)) :
    supportMultiplicity (copies H (G.comap π)) Prod.fst W =
      supportMultiplicity (copies H G) Prod.fst (W.image π) := by
  classical
  unfold supportMultiplicity
  rw [← copies_comap_image H G π, Finset.filter_image,
    Finset.card_image_of_injective _ (relabelCopy_injective π)]
  congr 1
  apply Finset.filter_congr
  intro F _
  exact (Finset.image_subset_image_iff π.injective).symm

private theorem copyPairWeight_comap {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    copyPairWeight H (G.comap π) a b = copyPairWeight H G (π a) (π b) := by
  unfold copyPairWeight
  simp only [π.injective.eq_iff, supportMultiplicity_comap, Finset.image_insert, Finset.image_singleton]

private theorem pairJoin_card_bounds {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) {P : Copy n × Copy n} (hP : P ∈ overlappingCopyPairs H G) :
    (pairJoin P).1.card ≤ 2 * r ∧ (pairJoin P).2.card ≤ (2 * r) ^ 2 := by
  classical
  obtain ⟨hF, hQ⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hP).1
  have hvertices : (pairJoin P).1.card ≤ 2 * r := by
    change (P.1.1 ∪ P.2.1).card ≤ 2 * r
    calc
      (P.1.1 ∪ P.2.1).card ≤ P.1.1.card + P.2.1.card := Finset.card_union_le _ _
      _ = 2 * r := by rw [copy_card hF, copy_card hQ, two_mul]
  have hedges : (pairJoin P).2 ⊆ (pairJoin P).1 ×ˢ (pairJoin P).1 := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨hu, hv⟩ := Finset.mem_product.mp (copy_edges_subset hF he)
      exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
    · obtain ⟨hu, hv⟩ := Finset.mem_product.mp (copy_edges_subset hQ he)
      exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩
  exact ⟨hvertices, (Finset.card_le_card hedges).trans (by
    rw [Finset.card_product, ← pow_two]
    exact Nat.pow_le_pow_left hvertices _)⟩

private def pairJoinMultiplicity (r : ℕ) : ℕ :=
  (2 ^ (2 * r) * 2 ^ ((2 * r) ^ 2)) ^ 2

/-- The number of ordered pairs realizing a fixed two-shared join is uniformly
bounded by the number of ways of selecting two subgraphs of that join. -/
private theorem card_pairJoin_fiber_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (Q : Copy n) :
    ((overlappingCopyPairs H G).filter (fun P => pairJoin P = Q)).card ≤
      pairJoinMultiplicity r := by
  classical
  let fiber := (overlappingCopyPairs H G).filter (fun P => pairJoin P = Q)
  let subgraphs := Q.1.powerset ×ˢ Q.2.powerset
  change fiber.card ≤ _
  by_cases h : fiber.Nonempty
  · obtain ⟨P, hP⟩ := h
    have hbounds := pairJoin_card_bounds H G (Finset.mem_filter.mp hP).1
    rw [(Finset.mem_filter.mp hP).2] at hbounds
    have hsub : fiber ⊆ subgraphs ×ˢ subgraphs := by
      intro F hF
      have hf := (Finset.mem_filter.mp hF).2
      have hv := congrArg Prod.fst hf
      have he := congrArg Prod.snd hf
      change F.1.1 ∪ F.2.1 = Q.1 at hv
      change F.1.2 ∪ F.2.2 = Q.2 at he
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, Finset.mem_product.mpr ?_⟩
      · exact ⟨Finset.mem_powerset.mpr (fun _ hx => hv ▸ Finset.mem_union_left _ hx),
          Finset.mem_powerset.mpr (fun _ hx => he ▸ Finset.mem_union_left _ hx)⟩
      · exact ⟨Finset.mem_powerset.mpr (fun _ hx => hv ▸ Finset.mem_union_right _ hx),
          Finset.mem_powerset.mpr (fun _ hx => he ▸ Finset.mem_union_right _ hx)⟩
    refine (Finset.card_le_card hsub).trans ?_
    simp only [subgraphs, Finset.card_product, Finset.card_powerset, pairJoinMultiplicity, pow_two]
    have hV := Nat.pow_le_pow_right (show 0 < 2 by decide) hbounds.1
    have hE := Nat.pow_le_pow_right (show 0 < 2 by decide) hbounds.2
    simpa only [pow_two] using Nat.mul_le_mul (Nat.mul_le_mul hV hE) (Nat.mul_le_mul hV hE)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem card_overlappingCopyPairs_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) :
    (overlappingCopyPairs H G).card ≤
      (joinCopies H G (IsTwoSharedTuple (k := 2))).card * pairJoinMultiplicity r := by
  classical
  rw [twoSharedJoinCopies_eq_image_pairs]
  let s := overlappingCopyPairs H G
  change s.card ≤ (s.image pairJoin).card * _
  have hmaps : ∀ P ∈ s, pairJoin P ∈ s.image pairJoin := fun _ hp =>
    Finset.mem_image_of_mem _ hp
  have hsum : (∑ Q ∈ s.image pairJoin, (s.filter (fun P => pairJoin P = Q)).card) =
      s.card := by
    simpa only [← Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ)))
  calc
    s.card = ∑ Q ∈ s.image pairJoin, (s.filter (fun P => pairJoin P = Q)).card := hsum.symm
    _ ≤ ∑ _Q ∈ s.image pairJoin, pairJoinMultiplicity r :=
      Finset.sum_le_sum fun Q _ => card_pairJoin_fiber_le H G Q
    _ = _ := by simp

/-- Equation (3.8), expressed using copy vertex sets and distinct join unions. -/
private theorem sum_sq_copySupportMultiplicity_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) :
    (∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun W => 2 ≤ W.card),
      (supportMultiplicity (copies H G) Prod.fst W : ℝ) ^ 2) ≤
        ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ) * twoSharedJoinCount 2 H G := by
  classical
  have hsum := sum_sq_supportMultiplicity_le (copies H G) Prod.fst r
    (fun F hF => (copy_card hF).le)
  change _ ≤ 2 ^ r * (overlappingCopyPairs H G).card at hsum
  have hbound := hsum.trans (Nat.mul_le_mul_left (2 ^ r) (card_overlappingCopyPairs_le H G))
  unfold twoSharedJoinCount
  exact_mod_cast (hbound.trans_eq (by ac_rfl))

/-- A sum over ordered distinct pairs is bounded by four times the sum over
two-element supports, since each such support has four ordered pairs within it. -/
private theorem sum_distinct_pair_weights_le {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : ∀ W, 0 ≤ f W) :
    (∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else f {a, b}) ≤
      4 * ∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun W => 2 ≤ W.card), f W := by
  classical
  let A := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let T := (Finset.univ : Finset (Finset (Fin n))).filter (fun W => W.card = 2)
  let pair := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))
  have hmaps : ∀ p ∈ A, pair p ∈ T := by
    intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pair, hn]⟩
  have hsum : (∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else f {a, b}) =
      ∑ p ∈ A, f (pair p) := by
    simp only [A, pair, Finset.sum_filter, Fintype.sum_prod_type, ite_not]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  calc
    (∑ W ∈ T, ∑ p ∈ A.filter (fun p => pair p = W), f (pair p)) ≤
        ∑ W ∈ T, 4 * f W := by
      apply Finset.sum_le_sum
      intro W hW
      have he : W.card = 2 := (Finset.mem_filter.mp hW).2
      have hsub : A.filter (fun p => pair p = W) ⊆ W ×ˢ W := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨h ▸ (by simp [pair]), h ▸ (by simp [pair])⟩
      have hc : (A.filter (fun p => pair p = W)).card ≤ 4 := by
        exact (Finset.card_le_card hsub).trans (by simp [he])
      calc
        (∑ p ∈ A.filter (fun p => pair p = W), f (pair p)) =
            (A.filter (fun p => pair p = W)).card * f W := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2
        _ ≤ 4 * f W := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf W)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.ge⟩)
      (fun W _ _ => mul_nonneg (by norm_num) (hf W))

private theorem copyPairWeight_sum_le {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) :
    (∑ a : Fin n, ∑ b : Fin n, copyPairWeight H G a b) ≤
      4 * ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ) * twoSharedJoinCount 2 H G := by
  let f := fun W : Finset (Fin n) => (supportMultiplicity (copies H G) Prod.fst W : ℝ) ^ 2
  have hsum := sum_distinct_pair_weights_le f (fun W => sq_nonneg
    (supportMultiplicity (copies H G) Prod.fst W : ℝ))
  have hbound := mul_le_mul_of_nonneg_left (sum_sq_copySupportMultiplicity_le H G)
    (show (0 : ℝ) ≤ 4 by norm_num)
  rw [mul_assoc]
  exact hsum.trans hbound

/-- Both orders of the two smaller vertices contribute equally. -/
private theorem sum_distinct_below_eq_twice_ordered {n : ℕ} (t : Fin n) (f : Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2), f p.1 * f p.2) =
      2 * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t),
        f a * f b := by
  classical
  let J := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.2 < t)
  let e := Equiv.prodComm (Fin n) (Fin n)
  have hswap (p : Fin n × Fin n) : p ∈ J.image e ↔ p.2 < p.1 ∧ p.1 < t := by
    constructor
    · rintro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      exact Finset.mem_image.mpr ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have hsplit : (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2) = J ∪ J.image e := by
    ext p
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hswap]
    constructor
    · rintro ⟨h₁, h₂, hn⟩
      exact (lt_or_gt_of_ne hn).elim (fun h => Or.inl ⟨h, h₂⟩) (fun h => Or.inr ⟨h, h₁⟩)
    · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
      · exact ⟨h.trans ht, ht, h.ne⟩
      · exact ⟨ht, h.trans ht, h.ne.symm⟩
  have hdisj : Disjoint J (J.image e) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.1.le) (hswap p |>.1 hs).1
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  simp only [show ∀ p : Fin n × Fin n, f (e p).1 * f (e p).2 = f p.1 * f p.2 from
    fun p => mul_comm _ _, J, Finset.sum_filter, Fintype.sum_prod_type, two_mul]

/-- Exchange the largest and smallest indices in the sum over increasing triples. -/
private theorem sum_increasing_triples_swap {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ a b, w a b = w b a) :
    (∑ t : Fin n, ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t),
      w a t * w b t) =
      ∑ a : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t),
        w a t * ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t), w t b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hat : a < t
  · rw [if_pos hat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hw b t]
  · rw [if_neg hat]
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨hab, hbt⟩ := (Finset.mem_filter.mp hb).2
    exact (hat (hab.trans hbt)).elim

/-- Bound the singleton-intersection contribution at a vertex by products
of the graph's pair weights at that vertex. -/
private theorem sum_singleton_overlap_copyMultiplicity_le {r n : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (t : Fin n) :
    let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
      2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
    let J := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2)
    (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ∩ p.2 = {t}),
      (supportMultiplicity (copies H G) Prod.fst p.1 : ℝ) ^ 2 *
        (supportMultiplicity (copies H G) Prod.fst p.2 : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ r) ^ 4 *
        ∑ p ∈ J, copyPairWeight H G p.1 t * copyPairWeight H G p.2 t := by
  classical
  dsimp only
  let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
    2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let cell := fun a : Fin n => A.filter (fun W => (W.erase t).max = (a : WithBot (Fin n)))
  let J := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < t ∧ p.2 < t ∧ p.1 ≠ p.2)
  let d := fun W => (supportMultiplicity (copies H G) Prod.fst W : ℝ) ^ 2
  have hcell (a : Fin n) (hat : a < t) :
      (∑ W ∈ cell a, d W) ≤ ((2 : ℝ) ^ r) ^ 2 * copyPairWeight H G a t := by
    simpa only [copyPairWeight, if_neg hat.ne, ← mul_pow] using
      sum_sq_supportMultiplicity_penultimate_le (copies H G) Prod.fst (cell a)
        (fun F hF => (copy_card hF).le) (fun W hW =>
          let hw := Finset.mem_filter.mp hW
          ⟨(Finset.mem_filter.mp hw.1).2.2, hw.2⟩)
  refine (sum_singleton_overlap_le t d (fun _ => sq_nonneg _)).trans ?_
  change (∑ p ∈ J, (∑ W ∈ cell p.1, d W) * (∑ U ∈ cell p.2, d U)) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
  calc
    (∑ W ∈ cell p.1, d W) * (∑ U ∈ cell p.2, d U) ≤
        (((2 : ℝ) ^ r) ^ 2 * copyPairWeight H G p.1 t) *
          (((2 : ℝ) ^ r) ^ 2 * copyPairWeight H G p.2 t) :=
      mul_le_mul (hcell p.1 ha) (hcell p.2 hb)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (copyPairWeight_nonneg H G _ _))
    _ = _ := by ring

/-- The vertex ordering controls the sum of products of two pair weights
meeting at their largest vertex. -/
private theorem exists_ordered_copyPairWeight_bound {r n : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    let C : ℝ := 4 * ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ)
    let D : ℝ := ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ)
    ∃ π : Equiv.Perm (Fin n),
      (∑ a : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => a < t),
        copyPairWeight H G (π a) (π t) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t),
            copyPairWeight H G (π t) (π b)) ≤
        C * Real.sqrt (Real.sqrt D * C) *
          (twoSharedJoinCount 2 H G * Real.sqrt (twoSharedJoinCount 2 H G)) *
          Real.sqrt (Real.sqrt (twoSharedJoinCount 4 H G)) := by
  dsimp only
  let C : ℝ := 4 * ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ)
  let D : ℝ := ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ)
  let Q := twoSharedJoinCount 2 H G
  let R := twoSharedJoinCount 4 H G
  let T := ∑ a : Fin n, ∑ b : Fin n, copyPairWeight H G a b
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => copyPairWeight_nonneg H G a b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q, twoSharedJoinCount]; positivity
  have hR : 0 ≤ R := by dsimp [R, twoSharedJoinCount]; positivity
  have htotal : T ≤ C * Q := copyPairWeight_sum_le H G
  obtain ⟨π, hπ⟩ := exists_ordered_weighted_pairs_bound (copyPairWeight H G)
    (copyPairWeight_nonneg H G) (Real.sqrt (D * R)) (Real.sqrt_nonneg _) (copyPairWeight_le H G)
  refine ⟨π, hπ.trans ?_⟩
  calc
    T * Real.sqrt (Real.sqrt (D * R) * T) ≤ C * Q * Real.sqrt (Real.sqrt (D * R) * (C * Q)) :=
      mul_le_mul htotal
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htotal (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _) (mul_nonneg hC hQ)
    _ = C * Real.sqrt (Real.sqrt D * C) * (Q * Real.sqrt Q) * Real.sqrt (Real.sqrt R) := by
      rw [Real.sqrt_mul hD,
        show Real.sqrt D * Real.sqrt R * (C * Q) = (Real.sqrt D * C) * (Q * Real.sqrt R) by ring,
        Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) hC), Real.sqrt_mul hQ]
      ring

/-- The sum of squared copy multiplicities for supports meeting only at
their common maximum. -/
private noncomputable def singletonOverlapWeight {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ t : Fin n,
    let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W =>
      2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
    ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ∩ p.2 = {t}),
      (supportMultiplicity (copies H G) Prod.fst p.1 : ℝ) ^ 2 *
        (supportMultiplicity (copies H G) Prod.fst p.2 : ℝ) ^ 2

/-- Count the surviving marked fourth-moment terms by the good joins and
the singleton-intersection sum. -/
private theorem card_surviving_support_families_le {r n : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (A : Finset (Fin n × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n)))))
    (hA : ∀ z ∈ A, NoSingleOccurrence z.2.2 ∧
      ∀ i, z.2.1 i ∈ copies H G ∧ z.2.2 i ⊆ (z.2.1 i).1 ∧
        2 ≤ (z.2.2 i).card ∧ (z.2.2 i).max = (z.1 : WithBot (Fin n))) :
    (A.card : ℝ) ≤ goodJoinCount H G *
      ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ) +
        (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) * singletonOverlapWeight H G := by
  classical
  let good := A.filter (fun z => IsGoodTuple r z.2.1)
  let pairs := fun (π : Equiv.Perm (Fin 4)) (t : Fin n) =>
    (A.filter (fun z => z.1 = t ∧
      z.2.2 (π 0) = z.2.2 (π 1) ∧ z.2.2 (π 2) = z.2.2 (π 3) ∧
      z.2.2 (π 0) ∩ z.2.2 (π 2) = {t})).image Prod.snd
  let E := fun (p : Equiv.Perm (Fin 4) × Fin n) => (pairs p.1 p.2).image (Prod.mk p.2)
  let U := (Finset.univ : Finset (Equiv.Perm (Fin 4) × Fin n)).biUnion E
  have hcover : A ⊆ good ∪ U := by
    intro z hz
    obtain ⟨hW, h⟩ := hA z hz
    rcases goodTuple_or_repeated_support_pair hr z.2.1 (fun i => copy_card (h i).1)
      z.2.2 (fun i => (h i).2.1) (fun i => (h i).2.2.1) hW z.1
      (fun i => Finset.mem_of_max (h i).2.2.2) with hg | ⟨π, hπ⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hg⟩)
    · apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨(π, z.1), Finset.mem_univ _, Finset.mem_image.mpr
        ⟨z.2, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl, hπ⟩, rfl⟩, rfl⟩⟩
  have hgood : good.card ≤ (joinCopies H G (IsGoodTuple r)).card *
      (2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 := by
    apply card_supported_good_families_le H G
    intro z hz
    obtain ⟨ha, hg⟩ := Finset.mem_filter.mp hz
    exact ⟨hg, fun i => let h := (hA z ha).2 i; ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have hlocal (π : Equiv.Perm (Fin 4)) (t : Fin n) :=
    card_supported_exceptional_at H G t π (pairs π t) (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hyA, ht, hrep⟩ := Finset.mem_filter.mp hy
      subst t
      exact ⟨(hA y hyA).2, hrep⟩)
  have hE (π : Equiv.Perm (Fin 4)) :
      (∑ t : Fin n, ((E (π, t)).card : ℝ)) ≤ singletonOverlapWeight H G := by
    unfold singletonOverlapWeight
    apply Finset.sum_le_sum
    intro t _
    dsimp only
    have he : (E (π, t)).card ≤ (pairs π t).card := Finset.card_image_le
    exact_mod_cast he.trans (hlocal π t)
  have hU : (U.card : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) *
      singletonOverlapWeight H G := by
    calc
      (U.card : ℝ) ≤ ∑ z : Equiv.Perm (Fin 4) × Fin n, ((E z).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          ((Finset.univ : Finset (Equiv.Perm (Fin 4) × Fin n)).biUnion E).card ≤ _)
      _ = ∑ π : Equiv.Perm (Fin 4), ∑ t : Fin n, ((E (π, t)).card : ℝ) :=
        Fintype.sum_prod_type _
      _ ≤ ∑ _π : Equiv.Perm (Fin 4), singletonOverlapWeight H G :=
        Finset.sum_le_sum fun π _ => hE π
      _ = _ := by simp
  have hcards : A.card ≤ good.card + U.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hg : (good.card : ℝ) ≤ goodJoinCount H G *
      ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ) := by
    unfold goodJoinCount
    rw [Nat.mul_assoc] at hgood
    exact_mod_cast hgood
  exact (show (A.card : ℝ) ≤ (good.card : ℝ) + U.card by exact_mod_cast hcards).trans
    (add_le_add hg hU)

/-- The fourth-moment sum is bounded by the number of surviving marked
families times the uniform bound for four normalized copy kernels. -/
private theorem martingaleFourthSum_le_join_and_singleton {r n c : ℕ} (hr : 2 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    martingaleFourthSum c H G ≤
      ((c : ℝ) / Real.sqrt (countVariance c H G)) ^ 4 *
        (goodJoinCount H G * ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ) +
         (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) * singletonOverlapWeight H G) := by
  classical
  let s := Real.sqrt (countVariance c H G)
  let K := (c : ℝ) / s
  have hs : 0 < s := Real.sqrt_pos.2 (countVariance_pos hr hc H G hCopies)
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hs.le
  let S := fun t : Fin n => (Finset.univ : Finset (Finset (Fin n))).filter
    (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let T := fun t => (Fintype.piFinset (fun _ : Fin 4 => S t)).filter NoSingleOccurrence
  let B := fun W : Fin 4 → Finset (Fin n) => Fintype.piFinset (fun i =>
    (copies H G).filter (fun F => W i ⊆ F.1))
  let I := (Finset.univ : Finset (Fin n)).sigma (fun t => (T t).sigma B)
  let mark := fun z : Σ _ : Fin n, Σ _ : Fin 4 → Finset (Fin n), Fin 4 → Copy n =>
    (z.1, z.2.2, z.2.1)
  let A := I.image mark
  have hmark : Function.Injective mark := by
    rintro ⟨t, W, F⟩ ⟨u, V, Q⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have hA := card_surviving_support_families_le hr H G A (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hy⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hyT, hyB⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hyS, hyW⟩ := Finset.mem_filter.mp hyT
    refine ⟨hyW, fun i => ?_⟩
    have hf := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hyB i)
    have hw := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hyS i)).2
    exact ⟨hf.1, hf.2, hw.1, hw.2⟩)
  have hterm (W : Fin 4 → Finset (Fin n)) :
      colorAverage (fun χ : Fin n → Fin c => ∏ j, normalizedSupportTerm H G (W j) χ) ≤
        K ^ 4 * (B W).card := by
    have hpoint (χ : Fin n → Fin c) :
        (∏ j, normalizedSupportTerm H G (W j) χ) ≤ K ^ 4 * (B W).card := by
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      calc
        (∏ j, |normalizedSupportTerm H G (W j) χ|) ≤
            ∏ j : Fin 4, K * (supportMultiplicity (copies H G) Prod.fst (W j) : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro j _
          rw [normalizedSupportTerm, abs_div, abs_of_nonneg hs.le]
          exact (div_le_div_of_nonneg_right
            (abs_supportTerm_le_multiplicity (show 0 < c by omega) H G (W j) χ) hs.le).trans_eq
              (by dsimp [K]; ring)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          simp only [B, Fintype.card_piFinset, Nat.cast_prod, supportMultiplicity]
    rw [← colorAverage_const (n := n) (show 0 < c by omega) (K ^ 4 * (B W).card)]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpoint χ) (by positivity)
  rw [martingaleFourthSum_eq_sum_supported]
  change (∑ t, ∑ W ∈ T t, colorAverage
    (fun χ : Fin n → Fin c => ∏ j, normalizedSupportTerm H G (W j) χ)) ≤ _
  calc
    _ ≤ ∑ t : Fin n, ∑ W ∈ T t, K ^ 4 * (B W).card :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun W _ => hterm W
    _ = K ^ 4 * (A.card : ℝ) := by
      rw [show A.card = I.card from Finset.card_image_of_injective _ hmark]
      simp only [I, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (pow_nonneg hK _)

/-- Lemma 3.5 for the finite support model. -/
private theorem exists_singletonOverlapWeight_le {r n : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    let C : ℝ := 4 * ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ)
    let D : ℝ := ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ)
    ∃ π : Equiv.Perm (Fin n), singletonOverlapWeight H (G.comap π) ≤
      (2 * ((2 : ℝ) ^ r) ^ 4) *
        (C * Real.sqrt (Real.sqrt D * C) *
          (twoSharedJoinCount 2 H G * Real.sqrt (twoSharedJoinCount 2 H G)) *
          Real.sqrt (Real.sqrt (twoSharedJoinCount 4 H G))) := by
  classical
  obtain ⟨π, hπ⟩ := exists_ordered_copyPairWeight_bound H G
  refine ⟨π, ?_⟩
  let w := copyPairWeight H (G.comap π)
  have hw (a b : Fin n) : w a b = w b a := by
    simp only [w, copyPairWeight, eq_comm (a := b), Finset.pair_comm]
  have hlocal (t : Fin n) :=
    (sum_singleton_overlap_copyMultiplicity_le H (G.comap π) t).trans_eq
      (congrArg (fun x : ℝ => ((2 : ℝ) ^ r) ^ 4 * x)
        (sum_distinct_below_eq_twice_ordered t (fun a => w a t)))
  let F := fun t : Fin n =>
    ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < t), w a t * w b t
  let K := ((2 : ℝ) ^ r) ^ 4
  have hsum : singletonOverlapWeight H (G.comap π) ≤ ∑ t, K * (2 * F t) :=
    Finset.sum_le_sum fun t _ => hlocal t
  have hfactor : (∑ t, K * (2 * F t)) = (2 * K) * (∑ t, F t) := by
    calc
      (∑ t, K * (2 * F t)) = ∑ t, (2 * K) * F t :=
        Finset.sum_congr rfl fun t _ => by ring
      _ = _ := (Finset.mul_sum ..).symm
  rw [hfactor] at hsum
  dsimp only [F, K] at hsum
  rw [sum_increasing_triples_swap w hw] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (by simpa only [w, copyPairWeight_comap] using hπ) (by positivity))

/-- The individual covariance is at most one, hence the variance is at most
the number of overlapping pairs and is bounded above by a constant multiple
of the two-shared join count. -/
private theorem countVariance_upper_twoShared {r n c : ℕ} (hr : 3 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    countVariance c H G ≤ (pairJoinMultiplicity r : ℝ) * twoSharedJoinCount 2 H G := by
  classical
  have hc' : 0 < c := by omega
  have upper (S T : Finset (Fin n)) :
      colorAverage (fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ) ≤ 1 := by
    unfold centeredMono
    rw [colorAverage_centered_product hc']
    have hmono (U : Finset (Fin n)) (χ : Fin n → Fin c) :
        0 ≤ monoOn U χ ∧ monoOn U χ ≤ 1 := by
      unfold monoOn
      split <;> norm_num
    have hp : colorAverage (fun χ : Fin n → Fin c => monoOn S χ * monoOn T χ) ≤ 1 := by
      rw [← colorAverage_const (n := n) hc' (1 : ℝ)]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ =>
        mul_le_one₀ (hmono S χ).2 (hmono T χ).1 (hmono T χ).2) (by positivity)
    have hz : 0 ≤ colorAverage (monoOn (c := c) S) * colorAverage (monoOn (c := c) T) :=
      mul_nonneg (colorAverage_nonneg _ fun χ => (hmono S χ).1)
        (colorAverage_nonneg _ fun χ => (hmono T χ).1)
    linarith
  rw [countVariance_eq_sum_overlappingCopyPairs (by omega) hc']
  calc
    (∑ F ∈ copies H G, ∑ Q ∈ (copies H G).filter (fun Q => 2 ≤ (F.1 ∩ Q.1).card),
        colorAverage (fun χ : Fin n → Fin c => centeredMono F.1 χ * centeredMono Q.1 χ)) ≤
        ∑ F ∈ copies H G, ∑ Q ∈ (copies H G).filter (fun Q => 2 ≤ (F.1 ∩ Q.1).card), (1 : ℝ) :=
      Finset.sum_le_sum fun F _ => Finset.sum_le_sum fun Q _ => upper F.1 Q.1
    _ = (overlappingCopyPairs H G).card := by
      rw [← show (∑ _P ∈ overlappingCopyPairs H G, (1 : ℝ)) =
        ((overlappingCopyPairs H G).card : ℝ) by simp]
      simp only [overlappingCopyPairs, Finset.sum_filter, Finset.sum_product]
    _ ≤ _ := by
      unfold twoSharedJoinCount
      rw [mul_comm]
      exact_mod_cast card_overlappingCopyPairs_le H G

private theorem colorAverage_mul_sum {n c : ℕ} {ι : Type*}
    (I : Finset ι) (f : (Fin n → Fin c) → ℝ) (g : ι → (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => f χ * (∑ i ∈ I, g i χ)) =
      ∑ i ∈ I, colorAverage (fun χ => f χ * g i χ) := by
  simp only [Finset.mul_sum, colorAverage_sum]

private theorem centeredMono_eq_of_eqOn {n c : ℕ} {S : Finset (Fin n)}
    {χ ψ : Fin n → Fin c} (h : ∀ v ∈ S, χ v = ψ v) :
    centeredMono S χ = centeredMono S ψ := by
  classical
  unfold centeredMono monoOn
  have heq : (∀ u ∈ S, ∀ v ∈ S, χ u = χ v) ↔
      ∀ u ∈ S, ∀ v ∈ S, ψ u = ψ v := by
    constructor <;> intro hp u hu v hv
    · rw [← h u hu, ← h v hv]
      exact hp u hu v hv
    · rw [h u hu, h v hv]
      exact hp u hu v hv
  simp only [heq]

/-- The kernel expansion of a centered monochromatic indicator starts at order
two, so its product with a function of an overlapping set of size at most one
has mean zero. -/
private theorem centeredMono_mul_average_eq_zero_of_small_overlap {n c : ℕ}
    (hc : 0 < c) {S T : Finset (Fin n)} (hS : S.Nonempty)
    (hsmall : (S ∩ T).card < 2) (f : (Fin n → Fin c) → ℝ)
    (hf : ∀ χ ψ, (∀ v ∈ T, χ v = ψ v) → f χ = f ψ) :
    colorAverage (fun χ => f χ * centeredMono S χ) = 0 := by
  classical
  have hexpand (χ : Fin n → Fin c) : centeredMono S χ =
      ∑ W ∈ S.powerset.filter (fun W => 2 ≤ W.card), copySubsetKernel S W χ := by
    unfold centeredMono monoOn
    rw [colorAverage_monoIndicator hS hc]
    exact centered_monoIndicator_expand hS χ
  rw [show (fun χ => f χ * centeredMono S χ) =
      (fun χ => f χ * (∑ W ∈ S.powerset.filter (fun W => 2 ≤ W.card),
        copySubsetKernel S W χ)) by funext χ; rw [hexpand], colorAverage_mul_sum]
  apply Finset.sum_eq_zero
  intro W hW
  obtain ⟨hW₁, hW₂⟩ := Finset.mem_filter.mp hW
  have hsub : W ⊆ S := Finset.mem_powerset.mp hW₁
  have hex : ∃ v ∈ W, v ∉ T := by
    by_contra! hc'
    have hsub' : W ⊆ S ∩ T := fun v hv => Finset.mem_inter.mpr ⟨hsub hv, hc' v hv⟩
    exact (not_le_of_gt hsmall) (hW₂.trans (Finset.card_le_card hsub'))
  obtain ⟨v, hv, hvT⟩ := hex
  have hf' (χ ψ : Fin n → Fin c) (he : ∀ w, w ≠ v → χ w = ψ w) : f χ = f ψ :=
    hf χ ψ (fun w hw => he w (fun e => hvT (e ▸ hw)))
  have hsum (χ : Fin n → Fin c) :
      f χ * copySubsetKernel S W χ =
        (∑ b : Fin c, f χ * colorKernel W b χ) * (1 / (c : ℝ)) ^ (S.card - W.card) := by
    rw [copySubsetKernel, ← mul_assoc, Finset.mul_sum]
  simp only [hsum, colorAverage_mul_const, colorAverage_sum]
  rw [Finset.sum_eq_zero, zero_mul]
  intro b _
  exact colorAverage_mul_kernel_eq_zero hv b f hf'

/-- Lemma 4.1(b): a mixed centered moment vanishes if one copy meets the
union of the remaining copies in fewer than two vertices. -/
private theorem centeredMono_product_zero_of_small_overlap {n c : ℕ} {ι : Type*}
    [DecidableEq ι] (hc : 0 < c) (I : Finset ι) (S : ι → Finset (Fin n)) {i : ι} (hi : i ∈ I)
    (hSi : (S i).Nonempty)
    (hsmall : ((S i) ∩ (I.erase i).biUnion S).card < 2) :
    colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, centeredMono (S j) χ) = 0 := by
  classical
  let f := fun χ : Fin n → Fin c => ∏ j ∈ I.erase i, centeredMono (S j) χ
  have hp (χ : Fin n → Fin c) :
      (∏ j ∈ I, centeredMono (S j) χ) = f χ * centeredMono (S i) χ :=
    (Finset.prod_erase_mul I _ hi).symm
  simp only [hp]
  apply centeredMono_mul_average_eq_zero_of_small_overlap hc hSi hsmall
  intro χ ψ h
  apply Finset.prod_congr rfl
  intro j hj
  exact centeredMono_eq_of_eqOn fun v hv => h v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)

private def pairMonoSupport {n : ℕ} (S T : Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  ![S ∪ T, T, S]

private def pairMonoWeight {n : ℕ} (c : ℕ) (S T : Finset (Fin n)) : Fin 3 → ℝ :=
  ![1, -colorAverage (monoOn (c := c) S), -colorAverage (monoOn (c := c) T)]

private theorem pairMonoSupport_subset_union {n : ℕ} (S T : Finset (Fin n)) (j : Fin 3) :
    pairMonoSupport S T j ⊆ S ∪ T := by
  fin_cases j
  · exact fun _ h => h
  · exact fun _ h => Finset.mem_union_right _ h
  · exact fun _ h => Finset.mem_union_left _ h

private theorem colorAverage_const_mul {n c : ℕ} (a : ℝ)
    (f : (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => a * f χ) = a * colorAverage f := by
  simpa only [mul_comm] using colorAverage_mul_const f a

private theorem colorAverage_add {n c : ℕ} (f g : (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => f χ + g χ) = colorAverage f + colorAverage g := by
  simp only [colorAverage, Finset.sum_add_distrib, add_div]

/-- The variance of a sum of squares expands into pairwise covariances. -/
private theorem colorAverage_quadratic_variance {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → Fin c) → ℝ) (hc : 0 < c) :
    colorAverage (fun χ =>
      ((∑ i ∈ s, f i χ ^ 2) - colorAverage (fun ψ => ∑ i ∈ s, f i ψ ^ 2)) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s,
        (colorAverage (fun χ => f i χ ^ 2 * f j χ ^ 2) -
          colorAverage (fun χ => f i χ ^ 2) * colorAverage (fun χ => f j χ ^ 2)) := by
  have center (g : (Fin n → Fin c) → ℝ) :
      colorAverage (fun χ => (g χ - colorAverage g) ^ 2) =
        colorAverage (fun χ => g χ ^ 2) - colorAverage g ^ 2 := by
    have expand : (fun χ => (g χ - colorAverage g) ^ 2) =
        fun χ => (g χ ^ 2 - g χ * (2 * colorAverage g)) + colorAverage g ^ 2 := by
      funext χ
      ring
    rw [expand, colorAverage_add, colorAverage_sub, colorAverage_mul_const, colorAverage_const hc]
    ring
  rw [center (fun χ => ∑ i ∈ s, f i χ ^ 2)]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, colorAverage_sum,
    Finset.sum_sub_distrib, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

private def colorCovariance {n c : ℕ} (f g : (Fin n → Fin c) → ℝ) : ℝ :=
  colorAverage (fun χ => f χ * g χ) - colorAverage f * colorAverage g

private theorem colorCovariance_sum_left {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → Fin c) → ℝ) (g : (Fin n → Fin c) → ℝ) :
    colorCovariance (fun χ => ∑ i ∈ s, f i χ) g =
      ∑ i ∈ s, colorCovariance (f i) g := by
  simp only [colorCovariance, Finset.sum_mul, colorAverage_sum, Finset.sum_sub_distrib]

private theorem colorCovariance_sum_right {n c : ℕ} {ι : Type*}
    (s : Finset ι) (f : (Fin n → Fin c) → ℝ) (g : ι → (Fin n → Fin c) → ℝ) :
    colorCovariance f (fun χ => ∑ i ∈ s, g i χ) =
      ∑ i ∈ s, colorCovariance f (g i) := by
  simp only [colorCovariance, Finset.mul_sum, colorAverage_sum, Finset.sum_sub_distrib]

/-- The diagonal contribution to the variance of realized quadratic
variation is bounded by the fourth-moment sum. -/
private theorem martingaleQuadraticVariance_le_fourth_add_offDiagonal {r n c : ℕ}
    (hc : 0 < c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) :
    martingaleQuadraticVariance c H G ≤ martingaleFourthSum c H G +
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        colorCovariance (fun χ : Fin n → Fin c => vertexIncrement H G u χ ^ 2)
          (fun χ => vertexIncrement H G v χ ^ 2) := by
  classical
  let f := fun u (χ : Fin n → Fin c) => vertexIncrement H G u χ
  have h : martingaleQuadraticVariance c H G =
      ∑ u : Fin n, ∑ v : Fin n, colorCovariance (fun χ => f u χ ^ 2) (fun χ => f v χ ^ 2) :=
    colorAverage_quadratic_variance Finset.univ f hc
  rw [h]
  unfold martingaleFourthSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  let cov := fun v => colorCovariance (fun χ => f u χ ^ 2) (fun χ => f v χ ^ 2)
  change (∑ v, cov v) ≤ colorAverage (fun χ => f u χ ^ 4) +
    ∑ v ∈ Finset.univ.erase u, cov v
  have hd : cov u ≤ colorAverage (fun χ => f u χ ^ 4) := by
    unfold cov colorCovariance
    have hpow (χ : Fin n → Fin c) : f u χ ^ 2 * f u χ ^ 2 = f u χ ^ 4 := by ring
    simp only [hpow]
    exact sub_le_self _ (mul_self_nonneg _)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), add_comm]
  exact add_le_add_right hd _

/-- Expand the covariance of squared increments over two ordered pairs
of supports, one pair at each increment vertex. -/
private theorem colorCovariance_increment_sq_eq_sum_supports {r n c : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    let S := fun t : Fin n => (Finset.univ : Finset (Finset (Fin n))).filter
      (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
    colorCovariance (fun χ : Fin n → Fin c => vertexIncrement H G u χ ^ 2)
      (fun χ => vertexIncrement H G v χ ^ 2) =
      ∑ a ∈ S u ×ˢ S u, ∑ b ∈ S v ×ˢ S v,
        supportPairCovariance c H G ![a.1, a.2, b.1, b.2] := by
  classical
  dsimp only
  let S := fun t : Fin n => (Finset.univ : Finset (Finset (Fin n))).filter
    (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let X := fun W (χ : Fin n → Fin c) => normalizedSupportTerm H G W χ
  have h (t : Fin n) : (fun χ : Fin n → Fin c => vertexIncrement H G t χ ^ 2) =
      fun χ => ∑ a ∈ S t ×ˢ S t, X a.1 χ * X a.2 χ := by
    funext χ
    rw [vertexIncrement_eq_sum_support H G t χ, Finset.sum_div, Finset.sum_product]
    change (∑ W ∈ S t, X W χ) ^ 2 = ∑ a ∈ S t, ∑ b ∈ S t, X a χ * X b χ
    simp only [pow_two, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h u, h v, colorCovariance_sum_left]
  simp only [colorCovariance_sum_right]
  rfl

/-- Bound the off-diagonal covariance sum by the good-join count. -/
private theorem offDiagonal_increment_covariance_le {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty) :
    (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      colorCovariance (fun χ : Fin n → Fin c => vertexIncrement H G u χ ^ 2)
        (fun χ => vertexIncrement H G v χ ^ 2)) ≤
      (2 * ((c : ℝ) / Real.sqrt (countVariance c H G)) ^ 4) *
        (goodJoinCount H G * ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ)) := by
  classical
  let S := fun t : Fin n => (Finset.univ : Finset (Finset (Fin n))).filter
    (fun W => 2 ≤ W.card ∧ W.max = (t : WithBot (Fin n)))
  let W := fun p : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n)) =>
    ![p.1.1, p.1.2, p.2.1, p.2.2]
  let keep := fun p => NoSingleOccurrence (W p) ∧
    2 ≤ ((W p 0 ∪ W p 1) ∩ (W p 2 ∪ W p 3)).card
  let P := fun (u v : Fin n) => ((S u ×ˢ S u) ×ˢ (S v ×ˢ S v)).filter keep
  let B := fun p => Fintype.piFinset (fun i : Fin 4 =>
    (copies H G).filter (fun F => W p i ⊆ F.1))
  let L := 2 * ((c : ℝ) / Real.sqrt (countVariance c H G)) ^ 4
  let I := (Finset.univ : Finset (Fin n)).sigma (fun u =>
    (Finset.univ.erase u).sigma (fun v => (P u v).sigma B))
  let mark : (Σ _ : Fin n, Σ _ : Fin n,
      Σ _ : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n)),
        Fin 4 → Copy n) → (Fin n × Fin n) × ((Fin 4 → Copy n) × (Fin 4 → Finset (Fin n))) :=
    fun z => ((z.1, z.2.1), z.2.2.2, W z.2.2.1)
  let A := I.image mark
  have hmark : Function.Injective mark := by
    rintro ⟨u, v, ⟨⟨a, b⟩, d, e⟩, F⟩ ⟨u', v', ⟨⟨a', b'⟩, d', e'⟩, F'⟩ he
    obtain ⟨hm, hp⟩ := Prod.mk.inj he
    obtain ⟨hf, hw⟩ := Prod.mk.inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    have ha : a = a' := congrFun hw (0 : Fin 4)
    have hb : b = b' := congrFun hw (1 : Fin 4)
    have hd : d = d' := congrFun hw (2 : Fin 4)
    have he' : e = e' := congrFun hw (3 : Fin 4)
    change F = F' at hf
    subst a' b' d' e' F'
    rfl
  have hcount := card_supported_good_offDiagonal_le H G A (by
    intro z hz
    obtain ⟨⟨u, v, p, F⟩, hI, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hI'⟩ := Finset.mem_sigma.mp hI
    obtain ⟨hvu, hI''⟩ := Finset.mem_sigma.mp hI'
    obtain ⟨hp, hB⟩ := Finset.mem_sigma.mp hI''
    obtain ⟨hpS, hkeep⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpS
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hu
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hv
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hd' := (Finset.mem_filter.mp hd).2
    have he' := (Finset.mem_filter.mp he).2
    have hF (i : Fin 4) : F i ∈ copies H G ∧ W p i ⊆ (F i).1 :=
      Finset.mem_filter.mp (Fintype.mem_piFinset.mp hB i)
    have hsize (i : Fin 4) : 2 ≤ (W p i).card := by
      fin_cases i
      · exact ha'.1
      · exact hb'.1
      · exact hd'.1
      · exact he'.1
    refine ⟨goodTuple_of_distinct_increment_vertices hr F (fun i => copy_card (hF i).1)
      (W p) (fun i => (hF i).2) hsize hkeep.1 (Finset.mem_erase.mp hvu).1.symm
      ⟨Finset.mem_of_max ha'.2, Finset.mem_of_max hb'.2⟩
      ⟨Finset.mem_of_max hd'.2, Finset.mem_of_max he'.2⟩ hkeep.2, hF, ha'.2, hd'.2⟩)
  have hsum (u v : Fin n) :
      colorCovariance (fun χ : Fin n → Fin c => vertexIncrement H G u χ ^ 2)
        (fun χ => vertexIncrement H G v χ ^ 2) =
      ∑ p ∈ P u v, supportPairCovariance c H G (W p) := by
    rw [colorCovariance_increment_sq_eq_sum_supports]
    change _ = ∑ p ∈ (((S u ×ˢ S u) ×ˢ (S v ×ˢ S v)).filter keep), _
    rw [Finset.sum_filter]
    conv_rhs => rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hk : keep (a, b)
    · rw [if_pos hk]
    · rw [if_neg hk]
      by_cases hw : NoSingleOccurrence (W (a, b))
      · exact supportPairCovariance_eq_zero_of_small_inter (by omega) H G _
          (lt_of_not_ge fun h => hk ⟨hw, h⟩)
      · exact supportPairCovariance_eq_zero_of_singleOccurrence H G _ hw
  calc
    _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ p ∈ P u v,
        supportPairCovariance c H G (W p) := by simp only [hsum]
    _ ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ p ∈ P u v, L * (B p).card := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro p _
      simpa only [B, Fintype.card_piFinset, Nat.cast_prod, supportMultiplicity] using
        supportPairCovariance_le_multiplicities hc hr H G hCopies (W p)
    _ = L * (A.card : ℝ) := by
      rw [show A.card = I.card from Finset.card_image_of_injective _ hmark]
      simp only [I, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [L]; positivity)
      unfold goodJoinCount
      rw [Nat.mul_assoc] at hcount
      exact_mod_cast hcount

/-- The variance of realized quadratic variation is controlled by the
fourth-moment sum and the good-join count. -/
private theorem martingaleQuadraticVariance_le_fourth_add_good {r n c : ℕ}
    (hr : 2 ≤ r) (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    martingaleQuadraticVariance c H G ≤ martingaleFourthSum c H G +
      (2 * ((c : ℝ) / Real.sqrt (countVariance c H G)) ^ 4) *
        (goodJoinCount H G * ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ)) :=
  (martingaleQuadraticVariance_le_fourth_add_offDiagonal (by omega) H G).trans
    (add_le_add_left (offDiagonal_increment_covariance_le hr hc H G hCopies) _)

/-- Both normalized martingale errors admit one uniform constant and one
ordering of the host vertices. -/
private theorem exists_martingale_join_error_bound (r c : ℕ) (hr : 3 ≤ r) (hc : 2 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)),
      (copies H G).Nonempty → ∃ π : Equiv.Perm (Fin n),
        let Q := twoSharedJoinCount 2 H G
        let E := goodJoinCount H G / Q ^ 2 +
          Real.rpow (twoSharedJoinCount 4 H G / Q ^ 2) (1 / 4 : ℝ)
        martingaleFourthSum c H (G.comap π) ≤ K * E ∧
          martingaleQuadraticVariance c H (G.comap π) ≤ K * E := by
  let C : ℝ := 4 * ((2 ^ r * pairJoinMultiplicity r : ℕ) : ℝ)
  let D : ℝ := ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 : ℕ)
  let γ := (2 * ((2 : ℝ) ^ r) ^ 4) * (C * Real.sqrt (Real.sqrt D * C))
  let α : ℝ := ((2 ^ (4 * r) * 2 ^ (4 * r ^ 2)) ^ 4 * (2 ^ r) ^ 4 : ℕ)
  let β : ℝ := Fintype.card (Equiv.Perm (Fin 4))
  let ℓ := ((c : ℝ) - 1) * (1 / (c : ℝ)) ^ (2 * r - 2)
  have hℓ : 0 < ℓ := by
    have hC : (2 : ℝ) ≤ c := by exact_mod_cast hc
    exact mul_pos (by linarith) (by positivity)
  have hα : 0 ≤ α := Nat.cast_nonneg _
  have hβ : 0 ≤ β := Nat.cast_nonneg _
  have hγ : 0 ≤ γ := by dsimp [γ, C]; positivity
  refine ⟨(c : ℝ) ^ 4 / ℓ ^ 2 * (3 * α + β * γ), by positivity, ?_⟩
  intro n H G hCopies
  obtain ⟨π, hπ⟩ := exists_singletonOverlapWeight_le H G
  let J := G.comap π
  have hJ : (copies H J).Nonempty := by
    rw [← copies_comap_image H G π] at hCopies
    exact Finset.image_nonempty.mp hCopies
  have hQ : 0 < twoSharedJoinCount 2 H J := twoSharedJoinCount_pos (by omega) H J hJ
  have hV : 0 < countVariance c H J := countVariance_pos (by omega) hc H J hJ
  have hv := countVariance_lower_twoShared hr hc H J
  have hU : singletonOverlapWeight H J ≤ γ *
      (twoSharedJoinCount 2 H J * Real.sqrt (twoSharedJoinCount 2 H J) *
        Real.sqrt (Real.sqrt (twoSharedJoinCount 4 H J))) := by
    simp only [J, twoSharedJoinCount_comap]
    exact hπ.trans_eq (by dsimp [γ, C, D]; ring)
  have hA := martingaleFourthSum_le_join_and_singleton (by omega) hc H J hJ
  have hB := martingaleQuadraticVariance_le_fourth_add_good (by omega) hc H J hJ
  have hA' : martingaleFourthSum c H J ≤
      ((c : ℝ) / Real.sqrt (countVariance c H J)) ^ 4 *
        (α * goodJoinCount H J + β * singletonOverlapWeight H J) := by
    simpa only [α, β, mul_comm (goodJoinCount H J)] using hA
  have hB' : martingaleQuadraticVariance c H J ≤ martingaleFourthSum c H J +
      2 * ((c : ℝ) / Real.sqrt (countVariance c H J)) ^ 4 * (α * goodJoinCount H J) := by
    simpa only [α, mul_comm (goodJoinCount H J)] using hB
  have hnorm := normalize_martingale_join_errors hQ
    (show 0 ≤ twoSharedJoinCount 4 H J by unfold twoSharedJoinCount; positivity)
    (show 0 ≤ goodJoinCount H J by unfold goodJoinCount; positivity)
    hV hℓ hα hβ hγ hv hU hA' hB'
  refine ⟨π, ?_⟩
  simpa only [J, twoSharedJoinCount_comap, goodJoinCount_comap] using hnorm.2

/-- The centered product of two intersecting-copy indicators is a linear
combination of centered indicators on their individual supports and union. -/
private theorem centered_pairMono_expand {n c : ℕ} (hc : 0 < c)
    {S T : Finset (Fin n)} (hST : (S ∩ T).Nonempty) (χ : Fin n → Fin c) :
    centeredMono S χ * centeredMono T χ -
      colorAverage (fun ψ : Fin n → Fin c => centeredMono S ψ * centeredMono T ψ) =
      ∑ j : Fin 3, pairMonoWeight c S T j * centeredMono (pairMonoSupport S T j) χ := by
  have hp (ψ : Fin n → Fin c) :
      centeredMono S ψ * centeredMono T ψ =
        monoOn (S ∪ T) ψ - colorAverage (monoOn (c := c) S) * monoOn T ψ -
          colorAverage (monoOn (c := c) T) * monoOn S ψ +
          colorAverage (monoOn (c := c) S) * colorAverage (monoOn (c := c) T) := by
    unfold centeredMono
    rw [monoOn_union_eq_mul_of_inter hST]
    ring
  simp only [hp, colorAverage_add, colorAverage_sub, colorAverage_const_mul,
    colorAverage_const hc]
  simp [Fin.sum_univ_three, pairMonoSupport, pairMonoWeight, centeredMono]
  ring

/-- Lemma 4.2. Two intersecting-copy pairs have factorized fourth product
moment if the unions of their respective supports share at most one vertex. -/
private theorem centeredMono_pairs_factor {n c : ℕ} (hc : 0 < c)
    {S T U V : Finset (Fin n)} (hST : (S ∩ T).Nonempty) (hUV : (U ∩ V).Nonempty)
    (hsmall : ((S ∪ T) ∩ (U ∪ V)).card < 2) :
    colorAverage (fun χ : Fin n → Fin c =>
      (centeredMono S χ * centeredMono T χ) * (centeredMono U χ * centeredMono V χ)) =
      colorAverage (fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ) *
        colorAverage (fun χ : Fin n → Fin c => centeredMono U χ * centeredMono V χ) := by
  classical
  let f := fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ
  let g := fun χ : Fin n → Fin c => centeredMono U χ * centeredMono V χ
  change colorAverage (fun χ => f χ * g χ) = colorAverage f * colorAverage g
  apply sub_eq_zero.mp
  rw [← colorAverage_centered_product hc]
  have hprod (χ : Fin n → Fin c) :
      (f χ - colorAverage f) * (g χ - colorAverage g) =
        ∑ i : Fin 3, ∑ j : Fin 3, (pairMonoWeight c S T i * pairMonoWeight c U V j) *
          (centeredMono (pairMonoSupport S T i) χ * centeredMono (pairMonoSupport U V j) χ) := by
    simp only [f, g, centered_pairMono_expand hc hST, centered_pairMono_expand hc hUV]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hprod, colorAverage_sum, colorAverage_const_mul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hle : ((pairMonoSupport S T i) ∩ (pairMonoSupport U V j)).card ≤
      ((S ∪ T) ∩ (U ∪ V)).card :=
    Finset.card_le_card fun _ hx => Finset.mem_inter.mpr
      ⟨pairMonoSupport_subset_union S T i (Finset.mem_inter.mp hx).1,
        pairMonoSupport_subset_union U V j (Finset.mem_inter.mp hx).2⟩
  rw [centeredMono_covariance_zero_of_small_inter hc (hle.trans_lt hsmall), mul_zero]

private def mixedMonoTerm {n : ℕ} (c : ℕ) {ι : Type*}
    (S : ι → Finset (Fin n)) (I A : Finset ι) [DecidableEq ι] : ℝ :=
  (∏ j ∈ I \ A, -colorAverage (monoOn (c := c) (S j))) *
    colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ A, monoOn (S j) χ)

/-- Expand the mixed centered moment by the subset of indicators kept in
each term. The complement contributes the product of their negative means. -/
private theorem centeredMono_mixedMoment_eq_sum {n c : ℕ} {ι : Type*}
    (I : Finset ι) (S : ι → Finset (Fin n)) [DecidableEq ι] :
    colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, centeredMono (S j) χ) =
      ∑ A ∈ I.powerset, mixedMonoTerm c S I A := by
  have hper (χ : Fin n → Fin c) :
      (∏ j ∈ I, centeredMono (S j) χ) =
        ∑ A ∈ I.powerset, (∏ j ∈ I \ A, -colorAverage (monoOn (c := c) (S j))) *
          ∏ j ∈ A, monoOn (S j) χ := by
    unfold centeredMono
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro A _
    exact mul_comm _ _
  simp only [hper, colorAverage_sum, colorAverage_const_mul, mixedMonoTerm]

/-- The term in the expansion using every indicator is their raw product
moment. Each proper subset contributes only to the error. -/
private theorem abs_centeredMono_mixedMoment_sub_main_le {n c : ℕ} {ι : Type*}
    (I : Finset ι) (S : ι → Finset (Fin n)) [DecidableEq ι] {R : ℝ}
    (hR : ∀ A ∈ I.powerset, A ≠ I → |mixedMonoTerm c S I A| ≤ R) :
    |colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, centeredMono (S j) χ) -
      colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, monoOn (S j) χ)| ≤
      ((2 ^ I.card - 1 : ℕ) : ℝ) * R := by
  classical
  have hI : I ∈ I.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have hmain : mixedMonoTerm c S I I =
      colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, monoOn (S j) χ) := by
    simp [mixedMonoTerm]
  rw [centeredMono_mixedMoment_eq_sum, ← Finset.sum_erase_add _ _ hI, hmain,
    add_sub_cancel_right]
  calc
    |∑ A ∈ I.powerset.erase I, mixedMonoTerm c S I A| ≤
        ∑ A ∈ I.powerset.erase I, |mixedMonoTerm c S I A| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ I.powerset.erase I, R :=
      Finset.sum_le_sum fun A hA => hR A (Finset.mem_erase.mp hA).2 (Finset.mem_erase.mp hA).1
    _ = _ := by simp [Finset.card_erase_of_mem hI, Finset.card_powerset]

/-- For four copies and at least thirty colors, an error of at most a
`1/c` fraction per proper subset leaves at least half the leading term.
The hypothesis isolates the combinatorial probability estimate of Lemma 4.1. -/
private theorem centeredMono_fourthMoment_lower_from_terms {n c : ℕ}
    (hc : 30 ≤ c) (S : Fin 4 → Finset (Fin n))
    (hR : ∀ A : Finset (Fin 4), A ≠ Finset.univ →
      |mixedMonoTerm c S Finset.univ A| ≤
        colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (S j) χ) / c) :
    (1 / 2 : ℝ) * colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (S j) χ) ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (S j) χ) := by
  classical
  let main := colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (S j) χ)
  have hm : 0 ≤ main := by
    unfold main
    apply colorAverage_nonneg
    intro χ
    apply Finset.prod_nonneg
    intro j _
    unfold monoOn
    split <;> norm_num
  have h := abs_centeredMono_mixedMoment_sub_main_le (c := c)
    (Finset.univ : Finset (Fin 4)) S (R := main / c) (fun A _ hA => hR A hA)
  norm_num [Finset.card_univ] at h
  have hc' : (30 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : 0 < (c : ℝ) := by linarith
  have hsmall : 15 * (main / c) ≤ main / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hc0]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hc')]
  change |colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (S j) χ) - main| ≤
    15 * (main / c) at h
  have hlower := (abs_le.mp h).1
  change (1 / 2 : ℝ) * main ≤ _
  linarith

/-- Two vertices are directly identified if one selected support contains both. -/
private def colorConstraint {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ j ∈ I, u ∈ S j ∧ v ∈ S j

/-- Quotienting by the clique constraints gives one variable per connected
component, including isolated host vertices. -/
private abbrev ConstraintClasses {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) :=
  Quot (colorConstraint I S)

private def respectsColorConstraints {ι : Type*} {n c : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (χ : Fin n → Fin c) : Prop :=
  ∀ j ∈ I, ∀ u ∈ S j, ∀ v ∈ S j, χ u = χ v

/-- Colorings obeying the clique constraints are in bijection with unrestricted
colorings of the equivalence classes. -/
private def constraintColoringEquiv {ι : Type*} {n c : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) :
    {χ : Fin n → Fin c // respectsColorConstraints I S χ} ≃
      (ConstraintClasses I S → Fin c) where
  toFun χ := Quot.lift χ.1 (fun u v ⟨j, hj, hu, hv⟩ => χ.2 j hj u hu v hv)
  invFun ψ := ⟨fun u => ψ (Quot.mk _ u), fun j hj u hu v hv =>
    congrArg ψ (Quot.sound ⟨j, hj, hu, hv⟩)⟩
  left_inv χ := Subtype.ext rfl
  right_inv ψ := by
    funext v
    refine Quot.inductionOn v ?_
    intro u
    rfl

/-- Enlarging the selected set of supports only merges constraint classes. -/
private def constraintClassesMap {ι : Type*} {n : ℕ}
    {I J : Finset ι} (h : I ⊆ J) (S : ι → Finset (Fin n)) :
    ConstraintClasses I S → ConstraintClasses J S :=
  Quot.lift (Quot.mk (colorConstraint J S)) fun _ _ ⟨i, hi, hu, hv⟩ =>
    Quot.sound ⟨i, h hi, hu, hv⟩

private theorem constraintClassesMap_surjective {ι : Type*} {n : ℕ}
    {I J : Finset ι} (h : I ⊆ J) (S : ι → Finset (Fin n)) :
    Function.Surjective (constraintClassesMap h S) := by
  intro y
  refine Quot.inductionOn y ?_
  intro u
  exact ⟨Quot.mk _ u, rfl⟩

private def constraintClassCount {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) : ℕ :=
  @Fintype.card (ConstraintClasses I S) (Fintype.ofFinite _)

private def touchedConstraintClasses {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (j : ι) : Finset (ConstraintClasses I S) := by
  classical
  exact (S j).image (Quot.mk (colorConstraint I S))

/-- Adding a support can merge only the classes it meets. At least one class
remains among the touched classes, and every untouched class remains distinct. -/
private theorem constraintClasses_insert_lower {ι : Type*} [DecidableEq ι] {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (j : ι) (hS : (S j).Nonempty) :
    constraintClassCount I S + 1 ≤
      constraintClassCount (insert j I) S + (touchedConstraintClasses I S j).card := by
  classical
  let A := ConstraintClasses I S
  let B := ConstraintClasses (insert j I) S
  let T := touchedConstraintClasses I S j
  let Outside := {x : A // x ∉ T}
  let collapse : A → Option Outside := fun q =>
    if h : q ∈ T then none else some ⟨q, h⟩
  let f : B → Option Outside := Quot.lift (fun u => collapse (Quot.mk _ u)) (by
    intro u v huv
    obtain ⟨i, hi, hu, hv⟩ := huv
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hu' : Quot.mk (colorConstraint I S) u ∈ T :=
        Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hv' : Quot.mk (colorConstraint I S) v ∈ T :=
        Finset.mem_image.mpr ⟨v, hv, rfl⟩
      simp only [collapse, dif_pos hu', dif_pos hv']
    · exact congrArg collapse (Quot.sound ⟨i, hi, hu, hv⟩))
  have hf : Function.Surjective f := by
    intro y
    cases y with
    | none =>
      obtain ⟨u, hu⟩ := hS
      refine ⟨Quot.mk _ u, ?_⟩
      have hu' : Quot.mk (colorConstraint I S) u ∈ T :=
        Finset.mem_image.mpr ⟨u, hu, rfl⟩
      change collapse (Quot.mk _ u) = none
      simp only [collapse, dif_pos hu']
    | some q =>
      obtain ⟨u, hu⟩ := Quot.mk_surjective q.1
      refine ⟨Quot.mk _ u, ?_⟩
      change collapse (Quot.mk _ u) = some q
      rw [hu]
      rw [show collapse q.1 = some q by
        simp only [collapse, dif_neg q.2]
        exact congrArg some (Subtype.ext rfl)]
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  have hcard : Fintype.card (Option Outside) ≤ Fintype.card B :=
    Fintype.card_le_of_surjective f hf
  have hcomp : Fintype.card Outside = Fintype.card A - T.card := by
    exact (Fintype.card_subtype_compl (fun x : A => x ∈ T)).trans
      (congrArg (Fintype.card A - ·) (Fintype.card_coe T))
  rw [Fintype.card_option, hcomp] at hcard
  have hT := Finset.card_le_univ T
  change Fintype.card A + 1 ≤ Fintype.card B + T.card
  change T.card ≤ Fintype.card A at hT
  omega

private theorem card_touchedConstraintClasses_le {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (j : ι) :
    (touchedConstraintClasses I S j).card ≤ (S j).card := by
  classical
  exact Finset.card_image_le

/-- If two distinct vertices are already identified, the new support meets
strictly fewer classes than it has vertices. -/
private theorem card_touchedConstraintClasses_lt_of_eq {ι : Type*} {n : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) {j : ι} {u v : Fin n}
    (hu : u ∈ S j) (hv : v ∈ S j) (hne : u ≠ v)
    (heq : Quot.mk (colorConstraint I S) u = Quot.mk (colorConstraint I S) v) :
    (touchedConstraintClasses I S j).card < (S j).card := by
  classical
  have himage : touchedConstraintClasses I S j =
      ((S j).erase u).image (Quot.mk (colorConstraint I S)) := by
    ext q
    constructor
    · rintro hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      by_cases hwu : w = u
      · subst w
        exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne.symm, hv⟩, heq.symm⟩
      · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwu, hw⟩, rfl⟩
    · rintro hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨w, Finset.mem_of_mem_erase hw, rfl⟩
  rw [himage]
  exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hu)

private theorem constraintClassCount_mono_bound {ι : Type*} [DecidableEq ι] {n r : ℕ}
    (A B : Finset ι) (S : ι → Finset (Fin n)) (hAB : A ⊆ B)
    (hS : ∀ j, (S j).Nonempty) (hs : ∀ j, (S j).card ≤ r) :
    constraintClassCount A S ≤ constraintClassCount B S + (r - 1) * (B.card - A.card) := by
  classical
  have hg (D : Finset ι) (hd : Disjoint A D) :
      constraintClassCount A S ≤ constraintClassCount (A ∪ D) S + (r - 1) * D.card := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert j D hj ih =>
      have hstep := constraintClasses_insert_lower (A ∪ D) S j (hS j)
      have hcard := (card_touchedConstraintClasses_le (A ∪ D) S j).trans (hs j)
      have hprev := ih (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hd)
      have hUnion : A ∪ insert j D = insert j (A ∪ D) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hUnion, Finset.card_insert_of_not_mem hj, Nat.mul_succ]
      have hr : 0 < r := (Finset.card_pos.mpr (hS j)).trans_le (hs j)
      omega
  have h := hg (B \ A) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hAB, Finset.card_sdiff hAB] at h

private theorem constraintClass_constant_union {α β : Type*} {f : α → β}
    {S T : Finset α} [DecidableEq α] (hST : (S ∩ T).Nonempty)
    (hS : ∀ u ∈ S, ∀ v ∈ S, f u = f v)
    (hT : ∀ u ∈ T, ∀ v ∈ T, f u = f v) :
    ∀ u ∈ S ∪ T, ∀ v ∈ S ∪ T, f u = f v := by
  obtain ⟨z, hz⟩ := hST
  have he (w : α) (hw : w ∈ S ∪ T) : f w = f z := by
    rcases Finset.mem_union.mp hw with hs | ht
    · exact hS w hs z (Finset.mem_inter.mp hz).1
    · exact hT w ht z (Finset.mem_inter.mp hz).2
  exact fun u hu v hv => (he u hu).trans (he v hv).symm

private theorem goodTuple_already_identified {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r)
    (hgood : IsGoodTuple r F) (i : Fin 4) :
    ∃ u ∈ (F i).1, ∃ v ∈ (F i).1, u ≠ v ∧
      Quot.mk (colorConstraint (Finset.univ.erase i) (fun j => (F j).1)) u =
        Quot.mk (colorConstraint (Finset.univ.erase i) (fun j => (F j).1)) v := by
  classical
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hπ : π 0 = i := Equiv.swap_apply_left _ _
  let E := (Finset.univ : Finset (Fin 4)).erase i
  let mk := Quot.mk (colorConstraint E (fun j => (F j).1))
  let W := fun j : Fin 4 => (F (π j)).1
  have hclass (j : Fin 4) (hj : j ≠ 0) : ∀ u ∈ W j, ∀ v ∈ W j, mk u = mk v := by
    intro u hu v hv
    have hj' : π j ≠ i := fun he => hj (π.injective (he.trans hπ.symm))
    exact Quot.sound ⟨π j, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩, hu, hv⟩
  have hcanonical :
      (E.biUnion fun j => (F j).1) = W 1 ∪ W 2 ∪ W 3 := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨j, rfl⟩ := π.surjective k
      rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with
        rfl | rfl | rfl | rfl
      · exact False.elim ((Finset.mem_erase.mp hk).1 hπ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvk)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvk)
      · exact Finset.mem_union_right _ hvk
    · intro hv
      have hin (j : Fin 4) (hj : j ≠ 0) (hvj : v ∈ W j) :
          v ∈ E.biUnion (fun k => (F k).1) :=
        Finset.mem_biUnion.mpr ⟨π j, Finset.mem_erase.mpr
          ⟨fun e => hj (π.injective (e.trans hπ.symm)), Finset.mem_univ _⟩, hvj⟩
      rcases Finset.mem_union.mp hv with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hin 1 (by decide) h1
        · exact hin 2 (by decide) h2
      · exact hin 3 (by decide) h3
  rcases goodTuple_double_overlap_or_connected_triple hr F hcard hgood π with
    ⟨j, hj, hpair⟩ | htriple
  · change 1 < ((F (π 0)).1 ∩ W j).card at hpair
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hpair
    rw [hπ] at hu hv
    exact ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, huv,
      hclass j hj u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2⟩
  · have h123 : ∀ u ∈ W 1 ∪ W 2 ∪ W 3, ∀ v ∈ W 1 ∪ W 2 ∪ W 3, mk u = mk v := by
      rcases htriple with ⟨h12, h13⟩ | ⟨h12, h23⟩ | ⟨h13, h23⟩
      · obtain ⟨z, hz⟩ := h13
        exact constraintClass_constant_union
          ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hz).1,
            (Finset.mem_inter.mp hz).2⟩⟩
          (constraintClass_constant_union h12 (hclass 1 (by decide)) (hclass 2 (by decide)))
          (hclass 3 (by decide))
      · obtain ⟨z, hz⟩ := h23
        exact constraintClass_constant_union
          ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hz).1,
            (Finset.mem_inter.mp hz).2⟩⟩
          (constraintClass_constant_union h12 (hclass 1 (by decide)) (hclass 2 (by decide)))
          (hclass 3 (by decide))
      · obtain ⟨z, hz⟩ := h13
        have h23class := constraintClass_constant_union h23 (hclass 2 (by decide)) (hclass 3 (by decide))
        have h' := constraintClass_constant_union
          ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩⟩
          (hclass 1 (by decide)) h23class
        simpa only [Finset.union_assoc] using h'
    have hshare := (goodTuple_copyOverlap_iff hr F i (hcard i)).1 (hgood.1 i)
    change 1 < ((F i).1 ∩ E.biUnion (fun j => (F j).1)).card at hshare
    rw [hcanonical] at hshare
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hshare
    exact ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, huv,
      h123 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2⟩

private theorem goodTuple_constraintClassCount_gap {n r : ℕ} (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r)
    (hgood : IsGoodTuple r F) (A : Finset (Fin 4)) (hA : A ≠ Finset.univ) :
    constraintClassCount A (fun i => (F i).1) + 1 ≤
      constraintClassCount Finset.univ (fun i => (F i).1) + (r - 1) * (4 - A.card) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, i ∉ A := by
    by_contra! h
    exact hA (Finset.eq_univ_of_forall h)
  let S := fun i => (F i).1
  let B := (Finset.univ : Finset (Fin 4)).erase i
  have hAB : A ⊆ B := fun j hj => Finset.mem_erase.mpr
    ⟨fun h => hi (h ▸ hj), Finset.mem_univ _⟩
  have hS (j : Fin 4) : (S j).Nonempty :=
    Finset.card_pos.mp (by change 0 < (F j).1.card; rw [hcard]; omega)
  have hstep := constraintClasses_insert_lower B S i (hS i)
  have hB : insert i B = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  rw [hB] at hstep
  obtain ⟨u, hu, v, hv, huv, hclasses⟩ := goodTuple_already_identified hr F hcard hgood i
  have hstrict := card_touchedConstraintClasses_lt_of_eq B S hu hv huv hclasses
  change (touchedConstraintClasses B S i).card < (F i).1.card at hstrict
  rw [hcard] at hstrict
  have hprev := constraintClassCount_mono_bound A B S hAB hS (fun j => (hcard j).le)
  have hBcard : B.card = 3 := by simp [B]
  have hAc : A.card ≤ 3 := (Finset.card_le_card hAB).trans_eq hBcard
  rw [hBcard] at hprev
  change constraintClassCount A S + 1 ≤ constraintClassCount Finset.univ S +
    (r - 1) * (4 - A.card)
  rw [show 4 - A.card = (3 - A.card) + 1 by omega, Nat.mul_succ]
  omega

open Classical in
private theorem prod_monoOn_eq_constraintIndicator {ι : Type*} {n c : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) (χ : Fin n → Fin c) :
    (∏ j ∈ I, monoOn (S j) χ) =
      if respectsColorConstraints I S χ then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj => if_pos (h j hj)
  · unfold respectsColorConstraints at h
    push_neg at h
    obtain ⟨j, hj, u, hu, v, hv, hne⟩ := h
    exact Finset.prod_eq_zero hj (if_neg (fun hall => hne (hall u hu v hv)))

/-- The probability that all selected copies are monochromatic is the number
of unconstrained colorings of their classes divided by the total colorings. -/
private theorem colorAverage_prod_monoOn_eq_classes {ι : Type*} {n c : ℕ}
    (I : Finset ι) (S : ι → Finset (Fin n)) :
    colorAverage (fun χ : Fin n → Fin c => ∏ j ∈ I, monoOn (S j) χ) =
      (c : ℝ) ^ constraintClassCount I S / (c : ℝ) ^ n := by
  classical
  letI : Fintype (ConstraintClasses I S) := Fintype.ofFinite _
  let T := (Finset.univ : Finset (Fin n → Fin c)).filter
    (fun χ => respectsColorConstraints I S χ)
  have hT : T.card = c ^ constraintClassCount I S := by
    let e : T ≃ (ConstraintClasses I S → Fin c) :=
      (Equiv.subtypeEquivRight (fun x => by simp [T])).trans (constraintColoringEquiv I S)
    simpa [Fintype.card_coe, Fintype.card_fun, constraintClassCount] using
      Fintype.card_congr e
  have hsum : (∑ χ : Fin n → Fin c,
      if respectsColorConstraints I S χ then (1 : ℝ) else 0) = (T.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [T]
  simp only [prod_monoOn_eq_constraintIndicator, colorAverage, hsum, hT, Nat.cast_pow]

private theorem colorAverage_monoOn_eq_inverse_pow {n c : ℕ}
    (hc : 0 < c) {S : Finset (Fin n)} (hS : S.Nonempty) :
    colorAverage (monoOn (c := c) S) = 1 / (c : ℝ) ^ (S.card - 1) := by
  have hcn : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc)
  have hcard : S.card - 1 + 1 = S.card := by
    have := Finset.card_pos.mpr hS
    omega
  unfold monoOn
  rw [colorAverage_monoIndicator hS hc, ← hcard, pow_succ, div_pow]
  norm_num only [one_pow]
  field_simp [hcn] <;> ring

/-- The class-count gap for a good quadruple converts directly to the
`1/c` bound for each proper-subset term. -/
private theorem goodTuple_mixedMonoTerm_le {n r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r) (hgood : IsGoodTuple r F)
    (A : Finset (Fin 4)) (hA : A ≠ Finset.univ) :
    |mixedMonoTerm c (fun j => (F j).1) Finset.univ A| ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (F j).1 χ) / c := by
  classical
  let S := fun j : Fin 4 => (F j).1
  let a := constraintClassCount A S
  let b := constraintClassCount Finset.univ S
  let p := (r - 1) * (4 - A.card)
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hgap : a + 1 ≤ b + p := goodTuple_constraintClassCount_gap hr F hcard hgood A hA
  have hmono (j : Fin 4) :
      colorAverage (monoOn (c := c) (S j)) = 1 / (c : ℝ) ^ (r - 1) := by
    have hS : (S j).Nonempty := Finset.card_pos.mp (by
      change 0 < (F j).1.card
      rw [hcard]
      omega)
    rw [colorAverage_monoOn_eq_inverse_pow (by omega) hS]
    change _ = _
    rw [show (S j).card = r from hcard j]
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin 4)) \ A,
      |-colorAverage (monoOn (c := c) (S j))|) = 1 / (c : ℝ) ^ p := by
    simp only [hmono, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (c : ℝ) ^ (r - 1)),
      Finset.prod_const, Finset.card_sdiff (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, div_pow, one_pow, ← pow_mul, p]
  change |mixedMonoTerm c S Finset.univ A| ≤ _
  rw [mixedMonoTerm, abs_mul, Finset.abs_prod, hprod,
    colorAverage_prod_monoOn_eq_classes, colorAverage_prod_monoOn_eq_classes,
    abs_of_nonneg (by positivity)]
  change (1 / (c : ℝ) ^ p) * ((c : ℝ) ^ a / (c : ℝ) ^ n) ≤
    ((c : ℝ) ^ b / (c : ℝ) ^ n) / (c : ℝ)
  rw [div_mul_div_comm, one_mul, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hpowers : (c : ℝ) ^ (a + 1) ≤ (c : ℝ) ^ (b + p) :=
    pow_le_pow_right₀ hc1 hgap
  rw [pow_add, pow_one, pow_add] at hpowers
  nlinarith [mul_le_mul_of_nonneg_right hpowers (pow_nonneg hc0.le n)]

/-- The good-quadruple fourth product moment is at least half its
uncentered leading term for palettes of size at least thirty. -/
private theorem goodTuple_fourthMoment_lower {n r c : ℕ} (hr : 2 ≤ r) (hc : 30 ≤ c)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r) (hgood : IsGoodTuple r F) :
    (1 / 2 : ℝ) * colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (F j).1 χ) ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (F j).1 χ) :=
  centeredMono_fourthMoment_lower_from_terms hc (fun j => (F j).1)
    (fun A hA => goodTuple_mixedMonoTerm_le hr (by omega) F hcard hgood A hA)

private theorem monoOn_join_le_prod {n c : ℕ} (F : Fin 4 → Copy n)
    (χ : Fin n → Fin c) :
    monoOn (join F).1 χ ≤ ∏ j, monoOn (F j).1 χ := by
  classical
  unfold monoOn
  split_ifs with h
  · have hprod : (∏ j : Fin 4,
        if ∀ u ∈ (F j).1, ∀ v ∈ (F j).1, χ u = χ v then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      apply if_pos
      intro u hu v hv
      exact h u (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩)
        v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩)
    rw [hprod]
  · apply Finset.prod_nonneg
    intro j _
    split <;> norm_num

private theorem colorAverage_monoOn_join_le_product {n c : ℕ} (F : Fin 4 → Copy n) :
    colorAverage (monoOn (c := c) (join F).1) ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (F j).1 χ) :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => monoOn_join_le_prod F χ)
    (by positivity)

/-- Each good quadruple's leading term has a positive lower bound that
depends only on its pattern order and the palette size. -/
private theorem goodTuple_fourthMoment_uniform_lower {n r c : ℕ} (hr : 2 ≤ r) (hc : 30 ≤ c)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r) (hgood : IsGoodTuple r F) :
    (1 / 2 : ℝ) * ((c : ℝ) * (1 / (c : ℝ)) ^ (4 * r)) ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (F j).1 χ) := by
  have hU : (join F).1.Nonempty := by
    have hF : (F 0).1.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨v, hv⟩ := hF
    exact ⟨v, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hv⟩⟩
  have hcardU : (join F).1.card ≤ 4 * r := by
    simpa only [join, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (fun j => (F j).1) r (fun j _ => (hcard j).le)
  have hx : 1 / (c : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < c by omega))).2
    simpa only [one_mul] using (show (1 : ℝ) ≤ c by exact_mod_cast (show 1 ≤ c by omega))
  have hbase : (c : ℝ) * (1 / (c : ℝ)) ^ (4 * r) ≤
      colorAverage (monoOn (c := c) (join F).1) := by
    unfold monoOn
    rw [colorAverage_monoIndicator hU (by omega)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hx hcardU)
      (by positivity)
  exact (mul_le_mul_of_nonneg_left
    (hbase.trans (colorAverage_monoOn_join_le_product F)) (by norm_num)).trans
    (goodTuple_fourthMoment_lower hr hc F hcard hgood)

private theorem centeredMono_pair_nonneg_le_union {n r c : ℕ} (hc : 2 ≤ c)
    {S T : Finset (Fin n)} (hS : S.card = r) (hT : T.card = r) :
    colorAverage (fun χ : Fin n → Fin c => centeredMono S χ * centeredMono T χ) ∈
      Set.Icc 0 ((c : ℝ) * (1 / (c : ℝ)) ^ (S ∪ T).card) := by
  have hc' : 0 < c := by omega
  by_cases h : 2 ≤ (S ∩ T).card
  · have hne : (S ∩ T).Nonempty := Finset.card_pos.mp (by omega)
    constructor
    · refine le_trans ?_ (monoCovariance_lower_of_inter_card_ge_two hc hS hT h)
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ c by omega))) (by positivity)
    · unfold centeredMono
      rw [monoCovariance_of_inter hc' hne]
      exact sub_le_self _ (by positivity)
  · rw [centeredMono_covariance_zero_of_small_inter hc' (by omega)]
    exact ⟨le_rfl, by positivity⟩

/-- For each pairing of a good quadruple the product of centered pair
moments is at most the leading fourth-product term divided by `c`. -/
private theorem goodTuple_pairMoments_le {n r c : ℕ} (hc : 2 ≤ c) (hr : 2 ≤ r)
    (F : Fin 4 → Copy n) (hcard : ∀ i, (F i).1.card = r) (hgood : IsGoodTuple r F)
    (π : Equiv.Perm (Fin 4)) :
    colorAverage (fun χ : Fin n → Fin c => centeredMono (F (π 0)).1 χ *
      centeredMono (F (π 1)).1 χ) *
    colorAverage (fun χ : Fin n → Fin c => centeredMono (F (π 2)).1 χ *
      centeredMono (F (π 3)).1 χ) ≤
      colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (F j).1 χ) / c := by
  let L := (F (π 0)).1 ∪ (F (π 1)).1
  let R := (F (π 2)).1 ∪ (F (π 3)).1
  let U := (join F).1
  have hU : U.Nonempty := by
    have hF : (F 0).1.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨v, hv⟩ := hF
    exact ⟨v, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hv⟩⟩
  have hboth : 2 ≤ (L ∩ R).card := goodTuple_pairUnion_inter_ge_two hgood hU π
  have hsum := Finset.card_union_add_card_inter L R
  have hUnion : U = L ∪ R := join_vertices_eq_pairUnions F π
  rw [← hUnion] at hsum
  have hcards : U.card + 2 ≤ L.card + R.card := by omega
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hx : 1 / (c : ℝ) ≤ 1 := (div_le_iff₀ hcR).2 (by simpa using hc1)
  have hL := centeredMono_pair_nonneg_le_union hc (hcard (π 0)) (hcard (π 1))
  have hR := centeredMono_pair_nonneg_le_union hc (hcard (π 2)) (hcard (π 3))
  have hmain : colorAverage (monoOn (c := c) U) =
      (c : ℝ) * (1 / (c : ℝ)) ^ U.card := colorAverage_monoIndicator hU (by omega)
  calc
    _ ≤ ((c : ℝ) * (1 / (c : ℝ)) ^ L.card) * ((c : ℝ) * (1 / (c : ℝ)) ^ R.card) :=
      mul_le_mul hL.2 hR.2 hR.1 (by positivity)
    _ = (c : ℝ) ^ 2 * (1 / (c : ℝ)) ^ (L.card + R.card) := by
      rw [pow_add]
      ring
    _ ≤ (c : ℝ) ^ 2 * (1 / (c : ℝ)) ^ (U.card + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hx hcards) (by positivity)
    _ = colorAverage (monoOn (c := c) U) / c := by
      rw [hmain, pow_add]
      field_simp [hcR.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (colorAverage_monoOn_join_le_product F) hcR.le

private def centerCumulantOfTuple {n c : ℕ} (F : Fin 4 → Copy n) : ℝ :=
  fourthJointCumulant (centeredMono (c := c) (F 0).1) (centeredMono (F 1).1)
    (centeredMono (F 2).1) (centeredMono (F 3).1)

private theorem fourthJointCumulant_permute {n c : ℕ}
    (f : Fin 4 → (Fin n → Fin c) → ℝ) (π : Equiv.Perm (Fin 4)) :
    fourthJointCumulant (f (π 0)) (f (π 1)) (f (π 2)) (f (π 3)) =
      fourthJointCumulant (f 0) (f 1) (f 2) (f 3) := by
  classical
  have h01 : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (π.injective h)
  have h02 : π 0 ≠ π 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (π.injective h)
  have h03 : π 0 ≠ π 3 := fun h => (by decide : (0 : Fin 4) ≠ 3) (π.injective h)
  have h12 : π 1 ≠ π 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (π.injective h)
  have h13 : π 1 ≠ π 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (π.injective h)
  have h23 : π 2 ≠ π 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (π.injective h)
  have hcases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hcases (π 0) with h0 | h0 | h0 | h0 <;>
    rcases hcases (π 1) with h1 | h1 | h1 | h1 <;>
    simp only [h0, h1, ne_eq, not_true_eq_false] at h01 <;>
    rcases hcases (π 2) with h2 | h2 | h2 | h2 <;>
    simp only [h0, h1, h2, ne_eq, not_true_eq_false] at h02 h12 <;>
    rcases hcases (π 3) with h3 | h3 | h3 | h3 <;>
    simp only [h0, h1, h2, h3, ne_eq, not_true_eq_false] at h03 h13 h23 <;>
    simp only [h0, h1, h2, h3, fourthJointCumulant, mul_assoc, mul_left_comm, mul_comm] <;>
    ring

private theorem centerCumulantOfTuple_permute {n c : ℕ}
    (F : Fin 4 → Copy n) (π : Equiv.Perm (Fin 4)) :
    centerCumulantOfTuple (c := c) (F ∘ π) = centerCumulantOfTuple (c := c) F :=
  fourthJointCumulant_permute (fun j => centeredMono (F j).1) π

private theorem centerCumulantOfTuple_zero_of_small_overlap {n r c : ℕ}
    (hc : 0 < c) (hr : 0 < r) (F : Fin 4 → Copy n) (hcard : ∀ j, (F j).1.card = r)
    (i : Fin 4) (hi : ((F i).1 ∩ (Finset.univ.erase i).biUnion (fun j => (F j).1)).card < 2) :
    centerCumulantOfTuple (c := c) F = 0 := by
  classical
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hπ : π 0 = i := Equiv.swap_apply_left _ _
  have hS : (F i).1.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hr)
  have hfull := centeredMono_product_zero_of_small_overlap (c := c) hc
    (Finset.univ : Finset (Fin 4)) (fun j => (F j).1) (Finset.mem_univ i) hS hi
  have hprod :
      colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (F (π j)).1 χ) = 0 := by
    have hp (χ : Fin n → Fin c) :
        (∏ j, centeredMono (F (π j)).1 χ) = ∏ j, centeredMono (F j).1 χ :=
      Equiv.prod_comp π (fun j => centeredMono (F j).1 χ)
    simp only [hp, hfull]
  have hcov (j : Fin 4) (hj : j ≠ 0) :
      colorAverage (fun χ : Fin n → Fin c =>
        centeredMono (F (π 0)).1 χ * centeredMono (F (π j)).1 χ) = 0 := by
    rw [hπ]
    apply centeredMono_covariance_zero_of_small_inter hc (lt_of_le_of_lt _ hi)
    apply Finset.card_le_card
    intro v hv
    have hπj : π j ≠ i := fun he => hj (π.injective (he.trans hπ.symm))
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
      Finset.mem_biUnion.mpr ⟨π j, Finset.mem_erase.mpr
        ⟨hπj, Finset.mem_univ _⟩, (Finset.mem_inter.mp hv).2⟩⟩
  rw [← centerCumulantOfTuple_permute F π]
  simp only [Fin.prod_univ_four] at hprod
  simp only [centerCumulantOfTuple, Function.comp_apply, fourthJointCumulant,
    hprod, hcov 1 (by decide), hcov 2 (by decide), hcov 3 (by decide), zero_mul, sub_zero]

private theorem centerCumulantOfTuple_zero_of_small_pair_cut {n c : ℕ}
    (hc : 0 < c) (F : Fin 4 → Copy n) (π : Equiv.Perm (Fin 4))
    (hST : ((F (π 0)).1 ∩ (F (π 1)).1).Nonempty)
    (hUV : ((F (π 2)).1 ∩ (F (π 3)).1).Nonempty)
    (hsmall : (((F (π 0)).1 ∪ (F (π 1)).1) ∩
      ((F (π 2)).1 ∪ (F (π 3)).1)).card < 2) :
    centerCumulantOfTuple (c := c) F = 0 := by
  classical
  let S := (F (π 0)).1
  let T := (F (π 1)).1
  let U := (F (π 2)).1
  let V := (F (π 3)).1
  have hcov {L R : Finset (Fin n)} (hl : L ⊆ S ∪ T) (hr : R ⊆ U ∪ V) :
      colorAverage (fun χ : Fin n → Fin c => centeredMono L χ * centeredMono R χ) = 0 := by
    apply centeredMono_covariance_zero_of_small_inter hc (lt_of_le_of_lt _ hsmall)
    exact Finset.card_le_card fun _ hv =>
      Finset.mem_inter.mpr ⟨hl (Finset.mem_inter.mp hv).1, hr (Finset.mem_inter.mp hv).2⟩
  have h1 := hcov (L := S) (R := U) (fun _ h => Finset.mem_union_left _ h)
    (fun _ h => Finset.mem_union_left _ h)
  have h2 := hcov (L := S) (R := V) (fun _ h => Finset.mem_union_left _ h)
    (fun _ h => Finset.mem_union_right _ h)
  have h := centeredMono_pairs_factor (c := c) hc hST hUV hsmall
  rw [← centerCumulantOfTuple_permute F π]
  change fourthJointCumulant (centeredMono S) (centeredMono T) (centeredMono U)
    (centeredMono (c := c) V) = 0
  unfold fourthJointCumulant
  simp only [mul_assoc] at h ⊢
  rw [h, h1, h2]
  simp only [zero_mul, sub_zero]
  exact sub_self _

private theorem pair_nonempty_of_small_cut {n : ℕ} (F : Fin 4 → Copy n)
    {i j k l : Fin 4} (hcover : ∀ w : Fin 4, w = i ∨ w = j ∨ w = k ∨ w = l)
    (hfirst : 2 ≤ ((F i).1 ∩ (Finset.univ.erase i).biUnion (fun d => (F d).1)).card)
    (hsmall : (((F i).1 ∪ (F j).1) ∩ ((F k).1 ∪ (F l).1)).card < 2) :
    ((F i).1 ∩ (F j).1).Nonempty := by
  classical
  by_contra h
  have hsub : ((F i).1 ∩ (Finset.univ.erase i).biUnion (fun d => (F d).1)) ⊆
      (((F i).1 ∪ (F j).1) ∩ ((F k).1 ∪ (F l).1)) := by
    intro v hv
    obtain ⟨hvi, hvo⟩ := Finset.mem_inter.mp hv
    obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp hvo
    have hdi := (Finset.mem_erase.mp hd).1
    rcases hcover d with rfl | rfl | rfl | rfl
    · exact (hdi rfl).elim
    · exact (h ⟨v, Finset.mem_inter.mpr ⟨hvi, hvd⟩⟩).elim
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvi, Finset.mem_union_left _ hvd⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvi, Finset.mem_union_right _ hvd⟩
  exact (not_le_of_gt hsmall) (hfirst.trans (Finset.card_le_card hsub))

private theorem centerCumulantOfTuple_zero_of_not_good {n r c : ℕ}
    (hc : 0 < c) (hr : 2 ≤ r) (F : Fin 4 → Copy n) (hcard : ∀ j, (F j).1.card = r)
    (hbad : ¬ IsGoodTuple r F) : centerCumulantOfTuple (c := c) F = 0 := by
  classical
  by_cases hfirst : ∀ i, 2 ≤ ((F i).1 ∩ (Finset.univ.erase i).biUnion (fun j => (F j).1)).card
  · have hfirst' : ∀ i,
        (join F).1.card - ((Finset.univ.erase i).biUnion (fun j => (F j).1)).card ≤ r - 2 :=
      fun i => (goodTuple_copyOverlap_iff hr F i (hcard i)).2 (hfirst i)
    have hsecond : ¬ ∀ π : Equiv.Perm (Fin 4), (join F).1.card ≤
        ((F (π 0)).1 ∪ (F (π 1)).1).card + ((F (π 2)).1 ∪ (F (π 3)).1).card - 2 :=
      fun hs => hbad ⟨hfirst', hs⟩
    push_neg at hsecond
    obtain ⟨π, hπ⟩ := hsecond
    let L := (F (π 0)).1 ∪ (F (π 1)).1
    let R := (F (π 2)).1 ∪ (F (π 3)).1
    have hcard' := Finset.card_union_add_card_inter L R
    rw [join_vertices_eq_pairUnions F π] at hπ
    change L.card + R.card - 2 < (L ∪ R).card at hπ
    have hsmall : (L ∩ R).card < 2 := by omega
    have hcover : ∀ j : Fin 4, j = π 0 ∨ j = π 1 ∨ j = π 2 ∨ j = π 3 := by
      intro j
      obtain ⟨k, rfl⟩ := π.surjective j
      rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) k with
        rfl | rfl | rfl | rfl <;> simp
    have hcover' : ∀ j : Fin 4, j = π 2 ∨ j = π 3 ∨ j = π 0 ∨ j = π 1 := by
      intro j
      have hj := hcover j
      tauto
    exact centerCumulantOfTuple_zero_of_small_pair_cut hc F π
      (pair_nonempty_of_small_cut F hcover (hfirst (π 0)) hsmall)
      (pair_nonempty_of_small_cut F hcover' (hfirst (π 2))
        (by simpa only [Finset.inter_comm] using hsmall)) hsmall
  · push_neg at hfirst
    obtain ⟨i, hi⟩ := hfirst
    exact centerCumulantOfTuple_zero_of_small_overlap hc (by omega) F hcard i hi

private def goodTupleCumulantFloor (r c : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ((c : ℝ) * (1 / (c : ℝ)) ^ (4 * r))

private theorem centerCumulantOfTuple_lower_of_good {n r c : ℕ} (hr : 2 ≤ r) (hc : 30 ≤ c)
    (F : Fin 4 → Copy n) (hcard : ∀ j, (F j).1.card = r) (hgood : IsGoodTuple r F) :
    goodTupleCumulantFloor r c ≤ centerCumulantOfTuple (c := c) F := by
  let M := colorAverage (fun χ : Fin n → Fin c => ∏ j, monoOn (F j).1 χ)
  let B := colorAverage (fun χ : Fin n → Fin c => ∏ j, centeredMono (F j).1 χ)
  let cov := fun i j : Fin 4 =>
    colorAverage (fun χ : Fin n → Fin c => centeredMono (F i).1 χ * centeredMono (F j).1 χ)
  have h01 : cov 0 1 * cov 2 3 ≤ M / c := by
    simpa only [cov, M, Equiv.refl_apply] using
      goodTuple_pairMoments_le (by omega : 2 ≤ c) hr F hcard hgood (Equiv.refl _)
  have h02 : cov 0 2 * cov 1 3 ≤ M / c := by
    simpa [cov, M, Equiv.swap_apply_def] using
      goodTuple_pairMoments_le (by omega : 2 ≤ c) hr F hcard hgood (Equiv.swap 1 2)
  have h03 : cov 0 3 * cov 1 2 ≤ M / c := by
    have h := goodTuple_pairMoments_le (by omega : 2 ≤ c) hr F hcard hgood (Equiv.swap 1 3)
    simpa [cov, M, Equiv.swap_apply_def, mul_comm] using h
  have hB : (1 / 2 : ℝ) * M ≤ B := goodTuple_fourthMoment_lower hr hc F hcard hgood
  have hB' := goodTuple_fourthMoment_uniform_lower hr hc F hcard hgood
  change (1 / 2 : ℝ) * ((c : ℝ) * (1 / (c : ℝ)) ^ (4 * r)) ≤ B at hB'
  have hM : 0 ≤ M := colorAverage_nonneg _ (fun χ =>
    Finset.prod_nonneg fun j _ => by unfold monoOn; split <;> norm_num)
  have hcR : (30 : ℝ) ≤ c := by exact_mod_cast hc
  have hsmall : 3 * (M / c) ≤ M / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (c : ℝ))]
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hcR)]
  unfold centerCumulantOfTuple fourthJointCumulant goodTupleCumulantFloor
  simp only [B, Fin.prod_univ_four] at hB hB'
  dsimp only [cov] at h01 h02 h03
  linarith

private theorem fourthJointCumulant_div_common {n c : ℕ}
    (f g h k : (Fin n → Fin c) → ℝ) (d : ℝ) :
    fourthJointCumulant (fun χ => f χ / d) (fun χ => g χ / d)
      (fun χ => h χ / d) (fun χ => k χ / d) =
    fourthJointCumulant f g h k / d ^ 4 := by
  have h2 (u v : (Fin n → Fin c) → ℝ) :
      colorAverage (fun χ => (u χ / d) * (v χ / d)) =
        colorAverage (fun χ => u χ * v χ) / d ^ 2 := by
    simp_rw [div_mul_div_comm]
    simp only [← pow_two, div_eq_mul_inv, colorAverage_mul_const]
  have h4 :
      colorAverage (fun χ => (f χ / d) * (g χ / d) * (h χ / d) * (k χ / d)) =
        colorAverage (fun χ => f χ * g χ * h χ * k χ) / d ^ 4 := by
    have hpoint (χ : Fin n → Fin c) :
        (f χ / d) * (g χ / d) * (h χ / d) * (k χ / d) =
          (f χ * g χ * h χ * k χ) * (d ^ 4)⁻¹ := by
      simp only [div_eq_mul_inv, inv_pow]
      ring
    simp only [hpoint]
    rw [colorAverage_mul_const, div_eq_mul_inv]
  simp only [fourthJointCumulant, h2, h4]
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [hd] <;> ring

private theorem normalizedCopyIndicator_eq_centeredMono {r n c : ℕ}
    (hr : 0 < r) (hc : 0 < c) {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin n)}
    {F : Copy n} (hF : F ∈ copies H G) (χ : Fin n → Fin c) :
    normalizedCopyIndicator H G F χ =
      centeredMono F.1 χ / Real.sqrt (countVariance c H G) := by
  have hcard := copy_card hF
  have hn : F.1.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hr)
  have hmono : (monoOn F.1 : (Fin n → Fin c) → ℝ) = copyMonoIndicator F :=
    funext fun _ => rfl
  have hmean : colorAverage (copyMonoIndicator (c := c) F) =
      (c : ℝ) * (1 / (c : ℝ)) ^ F.1.card :=
    colorAverage_monoIndicator hn hc
  simp only [normalizedCopyIndicator, centeredMono, hmono, hmean, hcard]

private def orderedCopyQuadruples {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) : Finset ((Copy n × Copy n) × (Copy n × Copy n)) :=
  (copies H G ×ˢ copies H G) ×ˢ (copies H G ×ˢ copies H G)

private def quadrupleFamily {n : ℕ} (P : (Copy n × Copy n) × (Copy n × Copy n)) :
    Fin 4 → Copy n :=
  ![P.1.1, P.1.2, P.2.1, P.2.2]

private theorem quadrupleFamily_card {r n : ℕ} {H : SimpleGraph (Fin r)}
    {G : SimpleGraph (Fin n)} {P : (Copy n × Copy n) × (Copy n × Copy n)}
    (hP : P ∈ orderedCopyQuadruples H G) : ∀ i, (quadrupleFamily P i).1.card = r := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hP
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp h₁
  obtain ⟨hD, hE⟩ := Finset.mem_product.mp h₂
  intro i
  fin_cases i
  · exact copy_card hA
  · exact copy_card hB
  · exact copy_card hD
  · exact copy_card hE

open Classical in
private theorem goodJoinCopies_eq_image_quadruples {r n : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) :
    joinCopies H G (IsGoodTuple r) =
      ((orderedCopyQuadruples H G).filter (fun P => IsGoodTuple r (quadrupleFamily P))).image
        (fun P => join (quadrupleFamily P)) := by
  classical
  ext Q
  constructor
  · intro hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hc, hg⟩ := (Finset.mem_filter.mp hF).2
    let P := ((F 0, F 1), (F 2, F 3))
    have hP : P ∈ orderedCopyQuadruples H G :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc 0, hc 1⟩,
        Finset.mem_product.mpr ⟨hc 2, hc 3⟩⟩
    have he : quadrupleFamily P = F := by
      funext j
      fin_cases j <;> rfl
    exact Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, he.symm ▸ hg⟩, by rw [he]⟩
  · intro hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hcopies, hg⟩ := Finset.mem_filter.mp hP
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hcopies
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp h₁
    obtain ⟨hD, hE⟩ := Finset.mem_product.mp h₂
    refine Finset.mem_image.mpr ⟨quadrupleFamily P, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨?_, hg⟩⟩, rfl⟩
    intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hD
    · exact hE

private theorem fourthMoment_sub_three_eq_sum_tuples {r n c : ℕ} (hr : 2 ≤ r)
    (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    fourthMoment c H G - 3 =
      ∑ P ∈ orderedCopyQuadruples H G,
        centerCumulantOfTuple (c := c) (quadrupleFamily P) / countVariance c H G ^ 2 := by
  rw [fourthMoment_sub_three_eq_sum_cumulant hr hc H G hCopies]
  simp only [orderedCopyQuadruples, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro D hD
  apply Finset.sum_congr rfl
  intro E hE
  have hr' : 0 < r := by omega
  have hc' : 0 < c := by omega
  have hv := countVariance_pos hr hc H G hCopies
  rw [funext (normalizedCopyIndicator_eq_centeredMono hr' hc' hA),
    funext (normalizedCopyIndicator_eq_centeredMono hr' hc' hB),
    funext (normalizedCopyIndicator_eq_centeredMono hr' hc' hD),
    funext (normalizedCopyIndicator_eq_centeredMono hr' hc' hE),
    fourthJointCumulant_div_common]
  change _ = fourthJointCumulant (centeredMono A.1) (centeredMono B.1)
    (centeredMono D.1) (centeredMono E.1) / countVariance c H G ^ 2
  rw [show Real.sqrt (countVariance c H G) ^ 4 =
    (Real.sqrt (countVariance c H G) ^ 2) ^ 2 by ring, Real.sq_sqrt hv.le]

private theorem goodJoin_lower_fourthMoment {r n c : ℕ} (hr : 3 ≤ r)
    (hc : 30 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    goodTupleCumulantFloor r c * goodJoinCount H G / countVariance c H G ^ 2 ≤
      fourthMoment c H G - 3 := by
  classical
  let L := goodTupleCumulantFloor r c
  let v := countVariance c H G
  have hL : 0 ≤ L := by unfold L goodTupleCumulantFloor; positivity
  have hv : 0 < v := countVariance_pos (by omega) (by omega) H G hCopies
  let good := (orderedCopyQuadruples H G).filter (fun P => IsGoodTuple r (quadrupleFamily P))
  have hcard : goodJoinCount H G ≤ good.card := by
    unfold goodJoinCount
    rw [goodJoinCopies_eq_image_quadruples]
    exact_mod_cast (Finset.card_image_le : (good.image (fun P => join (quadrupleFamily P))).card ≤ good.card)
  calc
    L * goodJoinCount H G / v ^ 2 ≤ L * (good.card : ℝ) / v ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hL) (by positivity)
    _ = ∑ P ∈ good, L / v ^ 2 := by simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ ∑ P ∈ orderedCopyQuadruples H G,
        centerCumulantOfTuple (c := c) (quadrupleFamily P) / v ^ 2 := by
      unfold good
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro P hP
      have hcards := quadrupleFamily_card hP
      split_ifs with hgood
      · exact div_le_div_of_nonneg_right
          (centerCumulantOfTuple_lower_of_good (by omega) hc _ hcards hgood) (by positivity)
      · rw [centerCumulantOfTuple_zero_of_not_good (by omega) (by omega) _ hcards hgood,
          zero_div]
    _ = _ := (fourthMoment_sub_three_eq_sum_tuples (by omega) (by omega) H G hCopies).symm

/-- Theorem 5.1, the uniform moment bound used in the converse. -/
theorem theorem_5_1 (r c m : ℕ) (hr : 3 ≤ r) (hc : 2 ≤ c) (hm : 0 < m) :
    ∃ C : ℝ, ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
      H.Connected → (copies H G).Nonempty → absoluteMoment c m H G ≤ C := by
  classical
  let q := 2 * m
  let C := ∑ d ∈ Finset.range (q * r + 1), (validOverlapPatterns q d).card *
    Real.sqrt (((d + 1 : ℕ) ^ d : ℝ) * (c : ℝ) ^ r) ^ q
  refine ⟨1 + C, ?_⟩
  intro H n G _ hCopies
  have hpoint (x : ℝ) : |x| ^ m ≤ 1 + x ^ q := by
    have hEven : Even q := ⟨m, two_mul m⟩
    have hqabs : |x| ^ q = x ^ q := by rw [← abs_pow, abs_of_nonneg (hEven.pow_nonneg x)]
    by_cases h : |x| ≤ 1
    · have hle : |x| ^ m ≤ 1 := by
        simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg x) h m)
      linarith [hEven.pow_nonneg x]
    · have hle := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (show m ≤ q by dsimp [q]; omega)
      rw [hqabs] at hle
      linarith
  have hc' : 0 < c := by omega
  have havg : absoluteMoment c m H G ≤
      colorAverage (fun χ => (1 : ℝ) + normalizedCount c H G χ ^ q) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpoint _) (by positivity)
  have hadd : colorAverage (fun χ => (1 : ℝ) + normalizedCount c H G χ ^ q) =
      1 + colorAverage (fun χ => normalizedCount c H G χ ^ q) := by
    calc
      colorAverage (fun χ => (1 : ℝ) + normalizedCount c H G χ ^ q) =
          colorAverage (fun _ : Fin n → Fin c => (1 : ℝ)) +
          colorAverage (fun χ => normalizedCount c H G χ ^ q) := by
        simp only [colorAverage, Finset.sum_add_distrib, add_div]
      _ = _ := by rw [colorAverage_const hc']
  rw [hadd] at havg
  exact havg.trans (add_le_add_left (average_even_normalizedCount_le hr hc H G hCopies) 1)

/-- The eighth absolute moment bounds the fourth-moment tail. -/
theorem fourthMoment_tail_le {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) {R : ℝ} (hR : 0 < R) :
    colorAverage (fun χ =>
      if R < |normalizedCount c H G χ| then normalizedCount c H G χ ^ 4 else 0) ≤
        absoluteMoment c 8 H G / R ^ 4 := by
  classical
  have hR4 : 0 < R ^ 4 := pow_pos hR _
  have hpoint (x : ℝ) : (if R < |x| then x ^ 4 else 0) ≤ |x| ^ 8 / R ^ 4 := by
    split
    · rename_i hx
      apply (le_div_iff₀ hR4).2
      calc
        x ^ 4 * R ^ 4 = |x| ^ 4 * R ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
        _ ≤ |x| ^ 4 * |x| ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le _) (by positivity)
        _ = |x| ^ 8 := by ring
    · positivity
  unfold absoluteMoment colorAverage
  calc
    (∑ χ : Fin n → Fin c,
        if R < |normalizedCount c H G χ| then normalizedCount c H G χ ^ 4 else 0) /
        (c : ℝ) ^ n ≤
        (∑ χ : Fin n → Fin c, |normalizedCount c H G χ| ^ 8 / R ^ 4) / (c : ℝ) ^ n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpoint _) (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      ring

/-- On a half-open interval the probability is the difference of two CDF values. -/
theorem colorAverage_interval {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) {a b : ℝ} (hab : a ≤ b) :
    colorAverage (fun χ =>
      if a < normalizedCount c H G χ ∧ normalizedCount c H G χ ≤ b
      then 1 else 0) =
      normalizedCDF c H G b - normalizedCDF c H G a := by
  classical
  have hpoint (z : ℝ) :
      (if a < z ∧ z ≤ b then (1 : ℝ) else 0) =
        (if z ≤ b then 1 else 0) - (if z ≤ a then 1 else 0) := by
    by_cases hza : z ≤ a
    · simp [hza, hza.trans hab, not_lt_of_ge hza]
    · by_cases hzb : z ≤ b <;> simp [hza, hzb, lt_of_not_ge hza]
  simp only [normalizedCDF, colorAverage, hpoint, Finset.sum_sub_distrib, sub_div]

/-- Pointwise CDF convergence gives convergence of probabilities of half-open intervals. -/
theorem tendsto_colorAverage_interval {r c : ℕ} {n : ℕ → ℕ}
    {H : SimpleGraph (Fin r)} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (h : TendsToStandardNormal c H G) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => colorAverage (fun χ =>
      if a < normalizedCount c H (G i) χ ∧ normalizedCount c H (G i) χ ≤ b
      then 1 else 0)) atTop (𝓝 (normalCDF b - normalCDF a)) := by
  simpa only [colorAverage_interval H _ hab] using (h b).sub (h a)

/-- Finite weighted sums of interval probabilities converge term by term. -/
theorem tendsto_weighted_intervals {r c : ℕ} {n : ℕ → ℕ}
    {H : SimpleGraph (Fin r)} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (h : TendsToStandardNormal c H G)
    {ι : Type*} (s : Finset ι) (lower upper weight : ι → ℝ)
    (hinterval : ∀ j ∈ s, lower j ≤ upper j) :
    Tendsto
      (fun i => ∑ j ∈ s, weight j * colorAverage (fun χ =>
        if lower j < normalizedCount c H (G i) χ ∧ normalizedCount c H (G i) χ ≤ upper j
        then 1 else 0))
      atTop (𝓝 (∑ j ∈ s, weight j * (normalCDF (upper j) - normalCDF (lower j)))) := by
  apply tendsto_finset_sum
  intro j hj
  exact tendsto_const_nhds.mul (tendsto_colorAverage_interval h (hinterval j hj))

private theorem normalizedCDF_mem_Icc {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (x : ℝ) :
    normalizedCDF c H G x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let f : (Fin n → Fin c) → ℝ :=
    fun χ => if normalizedCount c H G χ ≤ x then 1 else 0
  change 0 ≤ (∑ χ, f χ) / (c : ℝ) ^ n ∧
    (∑ χ, f χ) / (c : ℝ) ^ n ≤ 1
  have hsum : (∑ χ, f χ) ≤ ∑ _χ : Fin n → Fin c, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro χ _
    dsimp [f]
    split <;> norm_num
  have hcard : (∑ _χ : Fin n → Fin c, (1 : ℝ)) = (c : ℝ) ^ n := by
    simp [Fintype.card_fun]
  constructor
  · apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro χ _
    dsimp [f]
    split <;> norm_num
  · rw [hcard] at hsum
    by_cases h : (c : ℝ) ^ n = 0
    · simp [h]
    · have hpos : 0 < (c : ℝ) ^ n := lt_of_le_of_ne (by positivity) (Ne.symm h)
      exact (div_le_iff₀ hpos).2 (by simpa using hsum)

private def normalDensity (y : ℝ) : ℝ :=
  Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)

private theorem normalDensity_nonneg (y : ℝ) : 0 ≤ normalDensity y := by
  unfold normalDensity
  positivity

private theorem normalDensity_exponent (y : ℝ) :
    -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2) / 2 := by ring

private theorem normalDensity_integrable : Integrable normalDensity := by
  have h : Integrable (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  simpa only [normalDensity, normalDensity_exponent] using
    h.div_const (Real.sqrt (2 * Real.pi))

private theorem normalDensity_integral : (∫ y, normalDensity y) = 1 := by
  simp only [normalDensity, integral_div, ← normalDensity_exponent]
  rw [integral_gaussian (1 / 2)]
  have harg : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [harg, div_self (ne_of_gt (Real.sqrt_pos.2 (by positivity)))]

/-- The even moments of the standard normal density satisfy the usual
two-step recurrence. -/
private theorem normalDensity_evenMoment_step (k : ℕ) (hk : Even k) :
    (∫ x : ℝ, x ^ (k + 2) * normalDensity x) =
      ((k : ℝ) + 1) * ∫ x : ℝ, x ^ k * normalDensity x := by
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  let g : ℕ → ℝ → ℝ := fun k x => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hhalf (j : ℕ) :
      (∫ x in Set.Ioi (0 : ℝ), g j x) =
        (1 / 2 : ℝ) ^ (-((j : ℝ) + 1) / 2) * (1 / 2) *
          Real.Gamma (((j : ℝ) + 1) / 2) := by
    simpa only [g, Real.rpow_natCast, Real.rpow_two] using
      (integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (j : ℝ))
        (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg j)) hb)
  have hfull (j : ℕ) (hj : Even j) :
      (∫ x, g j x) = 2 * ∫ x in Set.Ioi (0 : ℝ), g j x := by
    rw [← integral_comp_abs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, ← abs_pow, abs_of_nonneg (hj.pow_nonneg x), abs_of_nonneg (sq_nonneg x)]
  have hratio : (∫ x, g (k + 2) x) = ((k : ℝ) + 1) * ∫ x, g k x := by
    rw [hfull (k + 2) (hk.add (by decide)), hfull k hk, hhalf, hhalf]
    push_cast
    have harg : ((k : ℝ) + 2 + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by ring
    have harg' : -((k : ℝ) + 2 + 1) / 2 = -((k : ℝ) + 1) / 2 - 1 := by ring
    have hpos : 0 < ((k : ℝ) + 1) / 2 := by positivity
    rw [harg, harg', Real.Gamma_add_one hpos.ne', Real.rpow_sub hb, Real.rpow_one]
    ring
  have hD (j : ℕ) : (∫ x : ℝ, x ^ j * normalDensity x) =
      (∫ x, g j x) / Real.sqrt (2 * Real.pi) := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, normalDensity, normalDensity_exponent, mul_div_assoc]
  rw [hD, hD, hratio, mul_div_assoc]

private theorem normalDensity_secondMoment : (∫ x : ℝ, x ^ 2 * normalDensity x) = 1 := by
  simpa [normalDensity_integral] using normalDensity_evenMoment_step 0 (by decide)

/-- The standard normal density has fourth moment three. -/
private theorem normalDensity_fourthMoment :
    (∫ x : ℝ, x ^ 4 * normalDensity x) = 3 := by
  simpa [normalDensity_secondMoment, show (2 : ℝ) + 1 = 3 by norm_num] using normalDensity_evenMoment_step 2 (by decide)

private theorem normalDensity_firstMoment : (∫ x : ℝ, x * normalDensity x) = 0 := by
  have hneg (x : ℝ) : (-x) * normalDensity (-x) = -(x * normalDensity x) := by
    simp [normalDensity, neg_sq]
  have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => x * normalDensity x)
  simp only [Function.comp_apply, hneg, integral_neg] at H
  linarith

private theorem normalCDF_mem_Icc (x : ℝ) : normalCDF x ∈ Set.Icc (0 : ℝ) 1 := by
  change 0 ≤ (∫ y in Set.Iic x, normalDensity y) ∧
    (∫ y in Set.Iic x, normalDensity y) ≤ 1
  exact ⟨integral_nonneg normalDensity_nonneg, by
    rw [← normalDensity_integral]
    exact setIntegral_le_integral normalDensity_integrable
      (Filter.Eventually.of_forall normalDensity_nonneg)⟩

private theorem normalCDF_sub_eq_interval {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a = ∫ x in Set.Ioc a b, normalDensity x := by
  change (∫ x in Set.Iic b, normalDensity x) -
    (∫ x in Set.Iic a, normalDensity x) = ∫ x in Set.Ioc a b, normalDensity x
  rw [← Set.Iic_diff_Iic,
    integral_diff measurableSet_Iic normalDensity_integrable.integrableOn (Set.Iic_subset_Iic.2 hab)]

/-- The limit of weighted interval probabilities equals the integral of the
corresponding weighted indicators against the standard normal density. -/
private theorem tendsto_weighted_intervals_integral {r c : ℕ} {n : ℕ → ℕ}
    {H : SimpleGraph (Fin r)} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (h : TendsToStandardNormal c H G)
    {ι : Type*} (s : Finset ι) (lower upper weight : ι → ℝ)
    (hinterval : ∀ j ∈ s, lower j ≤ upper j) :
    Tendsto
      (fun i => ∑ j ∈ s, weight j * colorAverage (fun χ =>
        if lower j < normalizedCount c H (G i) χ ∧ normalizedCount c H (G i) χ ≤ upper j
        then 1 else 0))
      atTop (𝓝 (∫ x : ℝ, ∑ j ∈ s,
        (Set.Ioc (lower j) (upper j)).indicator (fun y => weight j * normalDensity y) x)) := by
  have hterm (j : ι) :
      Integrable ((Set.Ioc (lower j) (upper j)).indicator
        (fun y => weight j * normalDensity y)) :=
    (normalDensity_integrable.const_mul (weight j)).indicator measurableSet_Ioc
  rw [integral_finset_sum s (fun j _ => hterm j)]
  have heq : (∑ j ∈ s, ∫ x : ℝ,
        (Set.Ioc (lower j) (upper j)).indicator (fun y => weight j * normalDensity y) x) =
      ∑ j ∈ s, weight j * (normalCDF (upper j) - normalCDF (lower j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      normalCDF_sub_eq_interval (hinterval j hj)]
  rw [heq]
  exact tendsto_weighted_intervals h s lower upper weight hinterval

/-- Uniform error in an integrand bounds the error in its coloring average. -/
private theorem colorAverage_uniform_error {n c : ℕ} (hc : 0 < c)
    {f g : (Fin n → Fin c) → ℝ} {δ : ℝ} (h : ∀ χ, |f χ - g χ| ≤ δ) :
    |colorAverage f - colorAverage g| ≤ δ := by
  have avg_mono {u v : (Fin n → Fin c) → ℝ} (huv : ∀ χ, u χ ≤ v χ) :
      colorAverage u ≤ colorAverage v :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => huv χ) (by positivity)
  rw [← colorAverage_sub, abs_le]
  constructor
  · simpa only [colorAverage_const hc] using
      (avg_mono (u := fun _ => -δ) (v := fun χ => f χ - g χ)
        fun χ => (abs_le.mp (h χ)).1)
  · simpa only [colorAverage_const hc] using
      (avg_mono (u := fun χ => f χ - g χ) (v := fun _ => δ)
        fun χ => (abs_le.mp (h χ)).2)

/-- A bound on the error from replacing a fourth power by its value at an
interval endpoint, for arguments in a fixed bounded interval. -/
private theorem fourth_power_error {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |x ^ 4 - y ^ 4| ≤ 4 * R ^ 3 * |x - y| := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hs (z : ℝ) (hz : |z| ≤ R) : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hsum : |x + y| ≤ 2 * R := by
    have h := abs_add_le x y
    linarith
  have hsq : |x ^ 2 + y ^ 2| ≤ 2 * R ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hs x hx, hs y hy]
  rw [show x ^ 4 - y ^ 4 = ((x - y) * (x + y)) * (x ^ 2 + y ^ 2) by ring,
    abs_mul, abs_mul]
  calc
    |x - y| * |x + y| * |x ^ 2 + y ^ 2| ≤
        (|x - y| * (2 * R)) * (2 * R ^ 2) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) hsq
        (abs_nonneg _) (by positivity)
    _ = 4 * R ^ 3 * |x - y| := by ring

/-- A point in a half-open interval of a monotone grid belongs to exactly one cell.
Repeated grid points give empty cells. -/
private theorem existsUnique_grid_cell (edge : ℕ → ℝ) (he : Monotone edge)
    {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc (edge 0) (edge N)) :
    ∃! j : ℕ, j < N ∧ x ∈ Set.Ioc (edge j) (edge (j + 1)) := by
  classical
  have hexists : ∃ k, x ≤ edge k := ⟨N, hx.2⟩
  have h0 : Nat.find hexists ≠ 0 := by
    intro heq
    have hh := Nat.find_spec hexists
    rw [heq] at hh
    exact (not_le_of_gt hx.1) hh
  let j := Nat.find hexists - 1
  have hj : j + 1 = Nat.find hexists := by
    dsimp [j]
    omega
  have hjN : j < N := by
    have hfind := Nat.find_min' hexists hx.2
    omega
  have hjx : x ∈ Set.Ioc (edge j) (edge (j + 1)) := by
    constructor
    · exact lt_of_not_ge (Nat.find_min hexists (by omega))
    · rw [hj]
      exact Nat.find_spec hexists
  refine ⟨j, ⟨hjN, hjx⟩, ?_⟩
  intro k hk
  rcases lt_trichotomy k j with hkj | heq | hjk
  · exact False.elim ((not_le_of_gt hjx.1) (hk.2.2.trans (he (by omega))))
  · exact heq
  · exact False.elim ((not_le_of_gt hk.2.1) (hjx.2.trans (he (by omega))))

/-- A weighted grid sum approximates the fourth power on the grid interval. -/
private theorem grid_fourth_power_error (edge : ℕ → ℝ) (he : Monotone edge)
    {N : ℕ} {x R δ : ℝ} (hx : x ∈ Set.Ioc (edge 0) (edge N))
    (hleft : -R ≤ edge 0) (hright : edge N ≤ R)
    (hmesh : ∀ j < N, edge (j + 1) - edge j ≤ δ) :
    |x ^ 4 - ∑ j ∈ Finset.range N,
      (Set.Ioc (edge j) (edge (j + 1))).indicator (fun _ => edge j ^ 4) x| ≤
      4 * R ^ 3 * δ := by
  classical
  obtain ⟨j, hj, huniq⟩ := existsUnique_grid_cell edge he hx
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr hj.1
  rw [Finset.sum_eq_single_of_mem j hjN (fun k hk hkj => by
    apply Set.indicator_of_not_mem
    intro hcell
    exact hkj (huniq k ⟨Finset.mem_range.mp hk, hcell⟩)),
    Set.indicator_of_mem hj.2]
  have hxR : |x| ≤ R := abs_le.mpr ⟨hleft.trans hx.1.le, hx.2.trans hright⟩
  have hejR : |edge j| ≤ R :=
    abs_le.mpr ⟨hleft.trans (he (Nat.zero_le j)), (he hj.1.le).trans hright⟩
  have hdist : |x - edge j| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hj.2.1.le)]
    exact (sub_le_sub_right hj.2.2 _).trans (hmesh j hj.1)
  exact (fourth_power_error hxR hejR).trans
    (mul_le_mul_of_nonneg_left hdist (by
      have : 0 ≤ R := (abs_nonneg x).trans hxR
      positivity))

/-- A bounded interval admits a uniform affine grid with any positive mesh bound. -/
private theorem exists_uniform_grid {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (N : ℕ) (edge : ℕ → ℝ), Monotone edge ∧ edge 0 = -R ∧ edge N = R ∧
      ∀ j < N, edge (j + 1) - edge j ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  have hpos : 0 < (N : ℝ) :=
    (div_pos (by positivity : 0 < 2 * R) hδ).trans hN
  let w := 2 * R / (N : ℝ)
  have hw : 0 < w := div_pos (by positivity) hpos
  have hwδ : w ≤ δ := by
    apply (div_le_iff₀ hpos).2
    simpa only [mul_comm δ] using ((div_lt_iff₀ hδ).1 hN).le
  refine ⟨N, fun j => -R + (j : ℝ) * w, ?_, by simp, ?_, ?_⟩
  · intro j k hjk
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hw.le) _
  · dsimp [w]
    field_simp [hpos.ne']
    <;> ring
  · intro j _
    dsimp only
    rw [Nat.cast_add, Nat.cast_one]
    calc
      -R + ((j : ℝ) + 1) * w - (-R + (j : ℝ) * w) = w := by ring
      _ ≤ δ := hwδ

/-- An approximation criterion with error bounds on both the sequence and the limit. -/
private theorem tendsto_of_approximations {f : ℕ → ℝ} {L : ℝ}
    (approx : ∀ ε > 0, ∃ (g : ℕ → ℝ) (M : ℝ),
      Tendsto g atTop (𝓝 M) ∧ (∀ i, |f i - g i| ≤ ε) ∧ |M - L| ≤ ε) :
    Tendsto f atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨g, M, hg, hfg, hML⟩ := approx (ε / 3) hδ
  filter_upwards [Metric.tendsto_nhds.1 hg (ε / 3) hδ] with i hi
  rw [Real.dist_eq] at hi ⊢
  calc
    |f i - L| = |(f i - g i) + ((g i - M) + (M - L))| := by
      congr 1
      ring
    _ ≤ |f i - g i| + (|g i - M| + |M - L|) :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < ε := by linarith [hfg i]

private def gridFourth (edge : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (Set.Ioc (edge j) (edge (j + 1))).indicator
    (fun _ => edge j ^ 4) x

private theorem gridFourth_error (edge : ℕ → ℝ) (he : Monotone edge)
    {N : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hleft : edge 0 = -R) (hright : edge N = R)
    (hmesh : ∀ j < N, edge (j + 1) - edge j ≤ δ) (x : ℝ) :
    |x ^ 4 - gridFourth edge N x| ≤ 4 * R ^ 3 * δ + |x| ^ 8 / R ^ 4 := by
  classical
  by_cases hx : x ∈ Set.Ioc (edge 0) (edge N)
  · exact (grid_fourth_power_error edge he hx hleft.ge hright.le hmesh).trans
      (le_add_of_nonneg_right (by positivity))
  · have hzero : gridFourth edge N x = 0 := by
      unfold gridFourth
      apply Finset.sum_eq_zero
      intro j hj
      apply Set.indicator_of_not_mem
      intro h
      exact hx ⟨lt_of_le_of_lt (he (Nat.zero_le j)) h.1,
        h.2.trans (he (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩
    have hlarge : R ≤ |x| := by
      by_contra! h
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h
      exact hx ⟨by simpa [hleft] using hlo, by simpa [hright] using hhi.le⟩
    have htail : x ^ 4 ≤ |x| ^ 8 / R ^ 4 := by
      apply (le_div_iff₀ (pow_pos hR _)).2
      have hx4 : |x| ^ 4 = x ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
      calc
        x ^ 4 * R ^ 4 = |x| ^ 4 * R ^ 4 := by rw [hx4]
        _ ≤ |x| ^ 4 * |x| ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hlarge _) (by positivity)
        _ = |x| ^ 8 := by ring
    rw [hzero, sub_zero, abs_of_nonneg (by positivity)]
    exact htail.trans (le_add_of_nonneg_left (by positivity))

private theorem colorAverage_gridFourth {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (edge : ℕ → ℝ) (N : ℕ) :
    colorAverage (fun χ => gridFourth edge N (normalizedCount c H G χ)) =
      ∑ j ∈ Finset.range N, edge j ^ 4 * colorAverage (fun χ =>
        if edge j < normalizedCount c H G χ ∧ normalizedCount c H G χ ≤ edge (j + 1)
        then 1 else 0) := by
  classical
  unfold colorAverage gridFourth
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : normalizedCount c H G χ ∈ Set.Ioc (edge j) (edge (j + 1))
  · simp [h, show edge j < normalizedCount c H G χ ∧
      normalizedCount c H G χ ≤ edge (j + 1) from h]
  · simp [h, show ¬ (edge j < normalizedCount c H G χ ∧
      normalizedCount c H G χ ≤ edge (j + 1)) from h]

private theorem normalDensity_pow_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * normalDensity x) := by
  have hm := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := (k : ℝ))
    (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  simpa only [normalDensity, normalDensity_exponent, Real.rpow_natCast, mul_div_assoc] using
    hm.div_const (Real.sqrt (2 * Real.pi))

private def standardNormalMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (normalDensity x))

private theorem normalDensity_measurable : Measurable normalDensity := by
  unfold normalDensity
  fun_prop

private theorem standardNormalMeasure_probability : IsProbabilityMeasure standardNormalMeasure := by
  refine ⟨?_⟩
  unfold standardNormalMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal normalDensity_integrable
      (Filter.Eventually.of_forall normalDensity_nonneg), normalDensity_integral, ENNReal.ofReal_one]

private theorem standardNormalMeasure_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂standardNormalMeasure) = ∫ x, f x * normalDensity x := by
  unfold standardNormalMeasure
  rw [integral_withDensity_eq_integral_toReal_smul normalDensity_measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (normalDensity_nonneg x), smul_eq_mul, mul_comm]

private theorem standardNormalMeasure_integrable (f : ℝ → ℝ)
    (hf : Integrable (fun x => f x * normalDensity x)) :
    Integrable f standardNormalMeasure := by
  unfold standardNormalMeasure
  apply (integrable_withDensity_iff_integrable_smul' normalDensity_measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (normalDensity_nonneg _), smul_eq_mul, mul_comm] using hf

private theorem standardNormalMeasure_moments :
    Integrable (fun y : ℝ => y) standardNormalMeasure ∧
      Integrable (fun y : ℝ => y ^ 2) standardNormalMeasure ∧
      Integrable (fun y : ℝ => |y| ^ 3) standardNormalMeasure ∧
      (∫ y : ℝ, y ∂standardNormalMeasure) = 0 ∧ (∫ y : ℝ, y ^ 2 ∂standardNormalMeasure) = 1 := by
  refine ⟨standardNormalMeasure_integrable _ ?_, standardNormalMeasure_integrable _
    (normalDensity_pow_integrable 2), standardNormalMeasure_integrable _ ?_, ?_, ?_⟩
  · simpa only [pow_one] using normalDensity_pow_integrable 1
  · have h := (normalDensity_pow_integrable 3).abs
    simpa only [abs_mul, abs_pow, abs_of_nonneg (normalDensity_nonneg _)] using h
  · simpa only [standardNormalMeasure_integral] using normalDensity_firstMoment
  · simpa only [standardNormalMeasure_integral] using normalDensity_secondMoment

private theorem standardNormalMeasure_cdf (x : ℝ) :
    standardNormalMeasure.real (Set.Iic x) = normalCDF x := by
  unfold standardNormalMeasure Measure.real normalCDF
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal normalDensity_integrable.integrableOn
      (Filter.Eventually.of_forall normalDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg normalDensity_nonneg)]
  rfl

private theorem normalDensity_grid_integrable (edge : ℕ → ℝ) (N : ℕ) :
    Integrable (fun x : ℝ => gridFourth edge N x * normalDensity x) := by
  classical
  unfold gridFourth
  simp_rw [Finset.sum_mul, ← Set.indicator_mul_left]
  exact integrable_finset_sum _ fun j _ =>
    (normalDensity_integrable.const_mul (edge j ^ 4)).indicator measurableSet_Ioc

private theorem normalDensity_grid_eval (edge : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range N, (Set.Ioc (edge j) (edge (j + 1))).indicator
      (fun y => edge j ^ 4 * normalDensity y) x) =
    gridFourth edge N x * normalDensity x := by
  classical
  simp only [gridFourth, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : x ∈ Set.Ioc (edge j) (edge (j + 1)) <;> simp [h]

private theorem colorAverage_grid_error {r n c : ℕ} (hc : 0 < c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (edge : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (h : ∀ x : ℝ, |x ^ 4 - gridFourth edge N x| ≤ a + |x| ^ 8 / b) :
    |fourthMoment c H G -
      colorAverage (fun χ => gridFourth edge N (normalizedCount c H G χ))| ≤
      a + absoluteMoment c 8 H G / b := by
  classical
  let f := fun χ : Fin n → Fin c => normalizedCount c H G χ ^ 4 -
    gridFourth edge N (normalizedCount c H G χ)
  have hbound : |colorAverage f| ≤ colorAverage
      (fun χ : Fin n → Fin c => a + |normalizedCount c H G χ| ^ 8 / b) := by
    unfold colorAverage
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) ^ n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun χ _ => h _)
  have hfactor : colorAverage
      (fun χ : Fin n → Fin c => a + |normalizedCount c H G χ| ^ 8 / b) =
      a + absoluteMoment c 8 H G / b := by
    conv_rhs => rw [← colorAverage_const (n := n) hc a]
    unfold absoluteMoment colorAverage
    simp only [Finset.sum_add_distrib, add_div, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hfactor, show colorAverage f = fourthMoment c H G -
    colorAverage (fun χ => gridFourth edge N (normalizedCount c H G χ)) from
      colorAverage_sub _ _] at hbound
  exact hbound

private theorem normalDensity_grid_error (edge : ℕ → ℝ) (N : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (h : ∀ x : ℝ, |x ^ 4 - gridFourth edge N x| ≤ a + |x| ^ 8 / b) :
    |3 - ∫ x : ℝ, gridFourth edge N x * normalDensity x| ≤
      a + (∫ x : ℝ, x ^ 8 * normalDensity x) / b := by
  have h4 := normalDensity_pow_integrable 4
  have hg := normalDensity_grid_integrable edge N
  have h8 := normalDensity_pow_integrable 8
  have hd := (normalDensity_integrable.const_mul a).add (h8.div_const b)
  rw [← normalDensity_fourthMoment, ← integral_sub h4 hg]
  calc
    |∫ x : ℝ, x ^ 4 * normalDensity x - gridFourth edge N x * normalDensity x| ≤
        ∫ x : ℝ, |x ^ 4 * normalDensity x - gridFourth edge N x * normalDensity x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, a * normalDensity x + (x ^ 8 * normalDensity x) / b := by
      apply integral_mono (h4.sub hg).abs hd
      intro x
      change |x ^ 4 * normalDensity x - gridFourth edge N x * normalDensity x| ≤
        a * normalDensity x + (x ^ 8 * normalDensity x) / b
      rw [← sub_mul, abs_mul, abs_of_nonneg (normalDensity_nonneg x)]
      calc
        |x ^ 4 - gridFourth edge N x| * normalDensity x ≤
            (a + |x| ^ 8 / b) * normalDensity x :=
          mul_le_mul_of_nonneg_right (h x) (normalDensity_nonneg x)
        _ = _ := by
          rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 8)]
          ring
    _ = _ := by rw [integral_add (normalDensity_integrable.const_mul a) (h8.div_const b),
      integral_const_mul, integral_div, normalDensity_integral, mul_one]

/-- Theorem 1.7, necessity for every fixed palette with at least two colors. -/
theorem theorem_1_7 {r c : ℕ} (hr : 3 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty) :
    TendsToStandardNormal c H G →
      Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3) := by
  classical
  intro hNormal
  obtain ⟨C, hC⟩ := theorem_5_1 r c 8 hr hc (by norm_num)
  let D := ∫ x : ℝ, x ^ 8 * normalDensity x
  apply tendsto_of_approximations
  intro ε hε
  let R := 1 + 2 * (|C| + |D|) / ε
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have htail : (|C| + |D|) / R ^ 4 ≤ ε / 2 := by
    apply (div_le_iff₀ (pow_pos hR _)).2
    have hpow : R ≤ R ^ 4 := by
      calc
        R = R * 1 ^ (3 : ℕ) := by ring
        _ ≤ R * R ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hR1 _) hR.le
        _ = _ := by ring
    have hRε : ε * R = ε + 2 * (|C| + |D|) := by
      dsimp [R]
      field_simp [hε.ne']
      <;> ring
    calc
      |C| + |D| ≤ ε / 2 * R := by
        rw [show ε / 2 * R = (ε * R) / 2 by ring, hRε]
        linarith only [hε]
      _ ≤ ε / 2 * R ^ 4 := mul_le_mul_of_nonneg_left hpow (by positivity)
  let δ := ε / (8 * R ^ 3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmeshError : 4 * R ^ 3 * δ = ε / 2 := by
    dsimp [δ]
    field_simp [hR.ne']
    <;> ring
  obtain ⟨N, edge, he, hleft, hright, hmesh⟩ := exists_uniform_grid hR hδ
  have hpoint := gridFourth_error edge he hR hδ.le hleft hright hmesh
  refine ⟨fun i => colorAverage (fun χ => gridFourth edge N (normalizedCount c H (G i) χ)),
    ∫ x : ℝ, gridFourth edge N x * normalDensity x, ?_, ?_, ?_⟩
  · have hlim := tendsto_weighted_intervals_integral hNormal (Finset.range N)
        edge (fun j => edge (j + 1)) (fun j => edge j ^ 4)
        (fun j _ => he (Nat.le_succ j))
    simpa only [colorAverage_gridFourth, normalDensity_grid_eval] using hlim
  · intro i
    have hle := colorAverage_grid_error (show 0 < c by omega) H (G i)
      edge N (4 * R ^ 3 * δ) (R ^ 4) hpoint
    rw [hmeshError] at hle
    exact hle.trans (by
      have hmoment := hC H (n i) (G i) hH (hCopies i)
      have htail' := (div_le_div_of_nonneg_right
        (show absoluteMoment c 8 H (G i) ≤ |C| + |D| from
          hmoment.trans ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg D)))) (by positivity : 0 ≤ R ^ 4)).trans htail
      linarith)
  · have hle := normalDensity_grid_error edge N (4 * R ^ 3 * δ) (pow_pos hR 4) hpoint
    rw [abs_sub_comm]
    apply hle.trans
    rw [hmeshError]
    have htail' := (div_le_div_of_nonneg_right
      (show D ≤ |C| + |D| from (le_abs_self D).trans
        (le_add_of_nonneg_left (abs_nonneg C))) (by positivity : 0 ≤ R ^ 4)).trans htail
    linarith

private theorem cdf_error_le_kolmogorov {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (x : ℝ) :
    |normalizedCDF c H G x - normalCDF x| ≤ kolmogorovDistance c H G := by
  unfold kolmogorovDistance
  refine le_ciSup (f := fun y => |normalizedCDF c H G y - normalCDF y|) ?_ x
  refine ⟨1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hcdf := normalizedCDF_mem_Icc (c := c) H G y
  have hnormal := normalCDF_mem_Icc y
  rw [abs_le]
  constructor <;> linarith [hcdf.1, hcdf.2, hnormal.1, hnormal.2]

/-- Theorem 1.4 reduces to the quantitative martingale approximation in
the finite coloring space. -/
private theorem join_error_of_martingale_approximation (r c : ℕ) (hr : 3 ≤ r)
    (hc : 2 ≤ c) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hNormal : ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
      (copies H G).Nonempty → kolmogorovDistance c H G ≤ K₀ *
        Real.rpow (martingaleFourthSum c H G + martingaleQuadraticVariance c H G) (1 / 5 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
        H.Connected → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤
          K * Real.rpow (goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2)
            (1 / 20 : ℝ) := by
  obtain ⟨K, hK, herror⟩ := exists_martingale_join_error_bound r c hr hc
  refine ⟨max 1 (K₀ * Real.rpow (2 * (K + K)) (1 / 5 : ℝ)),
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro H n G _ hCopies
  obtain ⟨π, hA, hB⟩ := herror n H G hCopies
  let J := G.comap π
  have hJ : (copies H J).Nonempty := by
    rw [← copies_comap_image H G π] at hCopies
    exact Finset.image_nonempty.mp hCopies
  have hOne : kolmogorovDistance c H J ≤ 1 := by
    unfold kolmogorovDistance
    apply ciSup_le
    intro x
    have h₁ := normalizedCDF_mem_Icc (c := c) H J x
    have h₂ := normalCDF_mem_Icc x
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have hFour : 0 ≤ twoSharedJoinCount 4 H G / twoSharedJoinCount 2 H G ^ 2 := by
    unfold twoSharedJoinCount
    positivity
  have hFour' : twoSharedJoinCount 4 H G / twoSharedJoinCount 2 H G ^ 2 ≤
      goodJoinCount H G / twoSharedJoinCount 2 H G ^ 2 :=
    div_le_div_of_nonneg_right (fourSharedJoinCount_le_good (by omega) H G) (sq_nonneg _)
  have h := quantitative_join_error hOne (martingaleFourthSum_nonneg c H J)
    (martingaleQuadraticVariance_nonneg c H J) hFour hFour' hK₀ hK hK
    (hNormal H n J hJ) hA hB
  simpa only [J, kolmogorovDistance_comap] using h

/-- Average one vertex color while retaining the colors at every other vertex. -/
private def coordinateColorMean {n c : ℕ} (v : Fin n) (f : (Fin n → Fin c) → ℝ)
    (χ : Fin n → Fin c) : ℝ :=
  (∑ a : Fin c, f (Function.update χ v a)) / (c : ℝ)

private theorem coordinateColorMean_eq_of_eq_off {n c : ℕ} (v : Fin n)
    (f : (Fin n → Fin c) → ℝ) {χ ψ : Fin n → Fin c} (h : ∀ w, w ≠ v → χ w = ψ w) :
    coordinateColorMean v f χ = coordinateColorMean v f ψ := by
  unfold coordinateColorMean
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  funext w
  by_cases hw : w = v
  · subst w
    simp
  · simp only [Function.update_of_ne hw, h w hw]

private theorem sum_update_sub_coordinateColorMean {n c : ℕ} (hc : 0 < c)
    (v : Fin n) (f : (Fin n → Fin c) → ℝ) (χ : Fin n → Fin c) :
    ∑ a : Fin c, (f (Function.update χ v a) -
      coordinateColorMean v f (Function.update χ v a)) = 0 := by
  have hkeep (a : Fin c) : coordinateColorMean v f (Function.update χ v a) =
      coordinateColorMean v f χ :=
    coordinateColorMean_eq_of_eq_off v f (fun _ hw => Function.update_of_ne hw _ _)
  simp only [hkeep, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, coordinateColorMean]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp [hcR]

/-- The coordinate average is the orthogonal projection onto functions
independent of that coordinate, for the uniform coloring measure. -/
private theorem colorAverage_coordinate_projection {n c : ℕ} (hc : 0 < c)
    (v : Fin n) (f : (Fin n → Fin c) → ℝ) :
    colorAverage (fun χ => (f χ - coordinateColorMean v f χ) ^ 2) =
      colorAverage (fun χ => f χ ^ 2) -
        colorAverage (fun χ => coordinateColorMean v f χ ^ 2) := by
  let m := coordinateColorMean v f
  have horth : colorAverage (fun χ => m χ * (f χ - m χ)) = 0 :=
    colorAverage_mul_eq_zero_of_sum_update (⟨0, hc⟩ : Fin c) m _
      (fun _ _ h => coordinateColorMean_eq_of_eq_off v f h)
      (sum_update_sub_coordinateColorMean hc v f)
  have he (χ : Fin n → Fin c) :
      f χ ^ 2 = ((f χ - m χ) ^ 2 + m χ ^ 2) + (m χ * (f χ - m χ)) * 2 := by ring
  have h : colorAverage (fun χ => f χ ^ 2) =
      colorAverage (fun χ => (f χ - m χ) ^ 2) + colorAverage (fun χ => m χ ^ 2) := by
    simp only [he, colorAverage_add, colorAverage_mul_const, horth, zero_mul, add_zero]
  change colorAverage (fun χ => (f χ - m χ) ^ 2) = _
  rw [h]
  simp only [m, add_sub_cancel_right]

/-- The centered coordinate increments are orthogonal. Their total squared
error is bounded by the sum of the uncentered second moments. -/
private theorem colorAverage_sum_coordinate_residual_sq_le {n c : ℕ} (hc : 0 < c)
    (f : Fin n → (Fin n → Fin c) → ℝ)
    (hf : ∀ v χ ψ, (∀ w ≤ v, χ w = ψ w) → f v χ = f v ψ) :
    colorAverage (fun χ => ((∑ v, f v χ) - ∑ v, coordinateColorMean v (f v) χ) ^ 2) ≤
      ∑ v, colorAverage (fun χ => f v χ ^ 2) := by
  classical
  let d (v : Fin n) (χ : Fin n → Fin c) := f v χ - coordinateColorMean v (f v) χ
  have hprefix (v : Fin n) (χ ψ : Fin n → Fin c) (h : ∀ w ≤ v, χ w = ψ w) :
      d v χ = d v ψ := by
    have hvalue : f v χ = f v ψ := hf v χ ψ h
    have hm : coordinateColorMean v (f v) χ = coordinateColorMean v (f v) ψ := by
      unfold coordinateColorMean
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply hf v
      intro w hw
      by_cases he : w = v
      · subst w
        simp
      · simp only [Function.update_of_ne he, h w hw]
    exact congrArg₂ (· - ·) hvalue hm
  have forward {u v : Fin n} (huv : u < v) :
      colorAverage (fun χ => d u χ * d v χ) = 0 :=
    colorAverage_mul_eq_zero_of_sum_update (⟨0, hc⟩ : Fin c) _ _
      (fun χ ψ h => hprefix u χ ψ fun w hw => h w (ne_of_lt (hw.trans_lt huv)))
      (sum_update_sub_coordinateColorMean hc v (f v))
  have horth {u v : Fin n} (h : u ≠ v) :
      colorAverage (fun χ => d u χ * d v χ) = 0 := by
    rcases lt_or_gt_of_ne h with huv | hvu
    · exact forward huv
    · simpa only [mul_comm] using forward hvu
  have hs : colorAverage (fun χ => (∑ v, d v χ) ^ 2) =
      ∑ v : Fin n, colorAverage (fun χ => (d v χ) ^ 2) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, colorAverage_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun u _ huv => horth huv)
  simp only [← Finset.sum_sub_distrib]
  change colorAverage (fun χ => (∑ v, d v χ) ^ 2) ≤ _
  rw [hs]
  apply Finset.sum_le_sum
  intro v _
  change colorAverage (fun χ => (f v χ - coordinateColorMean v (f v) χ) ^ 2) ≤ _
  rw [colorAverage_coordinate_projection hc]
  linarith [colorAverage_nonneg (fun χ => coordinateColorMean v (f v) χ ^ 2)
    (fun _ => sq_nonneg _)]

private theorem colorAverage_sq_le_add_errors {n c : ℕ}
    (f g : (Fin n → Fin c) → ℝ) (x : ℝ) :
    colorAverage (fun χ => (f χ - x) ^ 2) ≤
      2 * (colorAverage (fun χ => (f χ - g χ) ^ 2) +
        colorAverage (fun χ => (g χ - x) ^ 2)) := by
  have hpoint (χ : Fin n → Fin c) :
      0 ≤ ((f χ - g χ) ^ 2 + (g χ - x) ^ 2) * 2 - (f χ - x) ^ 2 := by
    nlinarith [sq_nonneg ((f χ - g χ) - (g χ - x))]
  have h := colorAverage_nonneg _ hpoint
  simp only [colorAverage_sub, colorAverage_add, colorAverage_mul_const] at h
  linarith

/-- Control the sum of exit durations by their conditional means and
the sum of their second moments. -/
private theorem colorAverage_elapsed_sq_error {n c : ℕ} (hc : 0 < c)
    (T : Fin n → (Fin n → Fin c) → ℝ)
    (hT : ∀ v χ ψ, (∀ w ≤ v, χ w = ψ w) → T v χ = T v ψ) :
    colorAverage (fun χ => ((∑ v, T v χ) - 1) ^ 2) ≤
      2 * ((∑ v, colorAverage (fun χ => T v χ ^ 2)) +
        colorAverage (fun χ => ((∑ v, coordinateColorMean v (T v) χ) - 1) ^ 2)) :=
  (colorAverage_sq_le_add_errors (fun χ => ∑ v, T v χ)
    (fun χ => ∑ v, coordinateColorMean v (T v) χ) 1).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (colorAverage_sum_coordinate_residual_sq_le hc T hT) _) (by norm_num))

private def predictableQuadraticVariation {r n : ℕ} (c : ℕ) (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (χ : Fin n → Fin c) : ℝ :=
  ∑ v : Fin n, coordinateColorMean v (fun ψ => vertexIncrement H G v ψ ^ 2) χ

private theorem predictableQuadraticVariation_error {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty) :
    colorAverage (fun χ => (predictableQuadraticVariation c H G χ - 1) ^ 2) ≤
      2 * (martingaleFourthSum c H G + martingaleQuadraticVariance c H G) := by
  let f (v : Fin n) (χ : Fin n → Fin c) := vertexIncrement H G v χ ^ 2
  have hres := colorAverage_sum_coordinate_residual_sq_le (by omega : 0 < c) f
    (fun v χ ψ h => congrArg (fun x : ℝ => x ^ 2) (vertexIncrement_eq_of_prefix H G v h))
  have hres' : colorAverage (fun χ => (realizedQuadraticVariation c H G χ -
      predictableQuadraticVariation c H G χ) ^ 2) ≤ martingaleFourthSum c H G := by
    simpa only [realizedQuadraticVariation, predictableQuadraticVariation, martingaleFourthSum,
      f, ← pow_mul, Nat.reduceMul] using hres
  have hreversed : colorAverage (fun χ => (predictableQuadraticVariation c H G χ -
      realizedQuadraticVariation c H G χ) ^ 2) ≤ martingaleFourthSum c H G := by
    convert hres' using 1
    congr 1
    funext χ
    ring
  have h := colorAverage_sq_le_add_errors (predictableQuadraticVariation c H G)
    (realizedQuadraticVariation c H G) 1
  have hvar : colorAverage (fun χ => (realizedQuadraticVariation c H G χ - 1) ^ 2) =
      martingaleQuadraticVariance c H G := by
    rw [martingaleQuadraticVariance, realizedQuadraticVariation_mean hr hc H G hCopies]
  rw [hvar] at h
  linarith

/-- A uniform centered finite law decomposes into a mass at zero and a mixture
of centered laws on pairs with one positive and one negative value, retaining
the original labels even when different labels give the same value. The
weights here sum to the cardinality prior to normalization. -/
private theorem centeredFiniteLaw_pair_mixture {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∑ i, x i = 0) (hpos : ∃ i, 0 < x i) :
    ∃ w : ι → ι → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f : ι → ℝ,
        (∑ i, f i) =
          (∑ i ∈ Finset.univ.filter (fun i => x i = 0), f i) +
          ∑ i ∈ Finset.univ.filter (fun i => 0 < x i),
            ∑ j ∈ Finset.univ.filter (fun j => x j < 0),
              w i j * ((-x j * f i + x i * f j) / (x i - x j)) := by
  classical
  let P := Finset.univ.filter (fun i => 0 < x i)
  let N := Finset.univ.filter (fun i => x i < 0)
  let Z := Finset.univ.filter (fun i => x i = 0)
  let M := ∑ i ∈ P, x i
  have hP (i) (hi : i ∈ P) : 0 < x i := (Finset.mem_filter.mp hi).2
  have hN (j) (hj : j ∈ N) : x j < 0 := (Finset.mem_filter.mp hj).2
  have hM : 0 < M := by
    obtain ⟨i, hi⟩ := hpos
    exact Finset.sum_pos' (fun j hj => (hP j hj).le)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hi⟩
  have split (g : ι → ℝ) :
      ∑ i, g i = (∑ i ∈ Z, g i) + (∑ i ∈ P, g i) + ∑ i ∈ N, g i := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · congr 1
      ext i
      simp only [P, N, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy (x i) 0 with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      rcases Finset.mem_union.mp hi with hz | hp
      · exact (hN i hj).ne (Finset.mem_filter.mp hz).2
      · exact (not_le_of_gt (hP i hp)) (hN i hj).le
    · exact Finset.disjoint_left.mpr (fun i hiZ hiP =>
        (hP i hiP).ne' (Finset.mem_filter.mp hiZ).2)
  have hneg : ∑ j ∈ N, -x j = M := by
    have h := split x
    have hz : ∑ i ∈ Z, x i = 0 :=
      Finset.sum_eq_zero fun _ hi => (Finset.mem_filter.mp hi).2
    rw [hx, hz, zero_add] at h
    rw [Finset.sum_neg_distrib]
    linarith
  refine ⟨fun i j => if i ∈ P ∧ j ∈ N then (x i - x j) / M else 0, ?_, ?_⟩
  · intro i j
    change 0 ≤ if i ∈ P ∧ j ∈ N then (x i - x j) / M else 0
    split
    · next h => exact div_nonneg (sub_nonneg.mpr ((hN j h.2).le.trans (hP i h.1).le)) hM.le
    · exact le_rfl
  · intro f
    change (∑ i, f i) = (∑ i ∈ Z, f i) +
      ∑ i ∈ P, ∑ j ∈ N, (if i ∈ P ∧ j ∈ N then (x i - x j) / M else 0) *
        ((-x j * f i + x i * f j) / (x i - x j))
    have heq : (∑ i ∈ P, ∑ j ∈ N, (if i ∈ P ∧ j ∈ N then (x i - x j) / M else 0) *
        ((-x j * f i + x i * f j) / (x i - x j))) =
        ∑ i ∈ P, ∑ j ∈ N, ((-x j * f i) / M + (x i * f j) / M) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos ⟨hi, hj⟩]
      have hd : x i - x j ≠ 0 := (sub_pos.mpr ((hN j hj).trans (hP i hi))).ne'
      field_simp [hd, hM.ne']
      <;> ring
    have hleft (i : ι) : (∑ j ∈ N, -x j * f i / M) = f i := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hneg]
      field_simp [hM.ne']
    have hright (j : ι) : (∑ i ∈ P, x i * f j / M) = f j := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change M * f j * M⁻¹ = _
      field_simp [hM.ne']
    rw [split f, heq]
    simp only [Finset.sum_add_distrib, hleft]
    rw [Finset.sum_comm (s := P) (t := N)]
    simp only [hright]
    exact add_assoc _ _ _

/-- An independent displacement envelope bounds the probability of crossing a
fixed threshold during a time window. -/
private theorem process_crossing_le_of_independent_envelope {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → ℝ) (R : Ω → ℝ)
    (s x L ε : ℝ) (hL : 0 ≤ L) (hX : Measurable (X s)) (hR : Measurable R)
    (hR₀ : ∀ ω, 0 ≤ R ω) (hRi : Integrable R μ)
    (hindep : μ.map (fun ω => (X s ω, R ω)) = (μ.map (X s)).prod (μ.map R))
    (hinterval : ∀ a b : ℝ, a ≤ b →
      (μ.map (X s)).real (Set.Icc a b) ≤ L * (b - a))
    (h1 : ∀ ω, |X 1 ω - X s ω| ≤ R ω)
    (hwindow : ∀ t : ℝ, |t - 1| ≤ ε ^ 2 → ∀ ω, |X t ω - X s ω| ≤ R ω) :
    μ.real {ω | ∃ t : ℝ, |t - 1| ≤ ε ^ 2 ∧
        ((X t ω ≤ x ∧ x < X 1 ω) ∨ (X 1 ω ≤ x ∧ x < X t ω))} ≤
      2 * L * ∫ ω, R ω ∂μ := by
  let S : Set (ℝ × ℝ) := {p | |p.1 - x| ≤ p.2}
  have hS : MeasurableSet S :=
    measurableSet_le ((continuous_abs.comp (continuous_fst.sub continuous_const)).measurable) measurable_snd
  have hsub : {ω | ∃ t : ℝ, |t - 1| ≤ ε ^ 2 ∧
        ((X t ω ≤ x ∧ x < X 1 ω) ∨ (X 1 ω ≤ x ∧ x < X t ω))} ⊆
      (fun ω => (X s ω, R ω)) ⁻¹' S := by
    rintro ω ⟨t, ht, hc⟩
    change |X s ω - x| ≤ R ω
    have ha := abs_le.mp (h1 ω)
    have hb := abs_le.mp (hwindow t ht ω)
    rcases hc with h | h <;> exact abs_le.mpr ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  apply (measureReal_mono hsub).trans
  change (μ ((fun ω => (X s ω, R ω)) ⁻¹' S)).toReal ≤ _
  rw [← Measure.map_apply (hX.prodMk hR) hS, hindep]
  haveI : IsProbabilityMeasure (μ.map (X s)) := isProbabilityMeasure_map hX.aemeasurable
  haveI : IsProbabilityMeasure (μ.map R) := isProbabilityMeasure_map hR.aemeasurable
  have hsec (r : ℝ) : (fun y => (y, r)) ⁻¹' S = Set.Icc (x - r) (x + r) := by
    ext y
    change |y - x| ≤ r ↔ x - r ≤ y ∧ y ≤ x + r
    rw [abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hlin :
      ((μ.map (X s)).prod (μ.map R)) S ≤ ENNReal.ofReal (2 * L * ∫ ω, R ω ∂μ) := by
    rw [Measure.prod_apply_symm hS, lintegral_map (measurable_measure_prodMk_right hS) hR]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hRi.const_mul _)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (by linarith) (hR₀ ω))]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [hsec]
    have hr := hR₀ ω
    have hb := hinterval (x - R ω) (x + R ω) (by linarith)
    have hmeasure : (μ.map (X s)) (Set.Icc (x - R ω) (x + R ω)) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hmeasure]
    apply ENNReal.ofReal_le_ofReal
    change (μ.map (X s)).real (Set.Icc (x - R ω) (x + R ω)) ≤ _
    convert hb using 1 <;> ring
  have hnonneg : 0 ≤ 2 * L * ∫ ω, R ω ∂μ :=
    mul_nonneg (by linarith) (integral_nonneg hR₀)
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin)

/-- Compare the laws at a random time and at time one using a threshold
crossing bound on deterministic windows around one. -/
private theorem stoppedProcess_cdf_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (T : Ω → ℝ) (K x : ℝ)
    (hK : 0 ≤ K) (hint : MeasureTheory.Integrable (fun ω => (T ω - 1) ^ 2) μ)
    (hcross : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      μ.real {ω | ∃ t : ℝ, |t - 1| ≤ ε ^ 2 ∧
        ((X t ω ≤ x ∧ x < X 1 ω) ∨ (X 1 ω ≤ x ∧ x < X t ω))} ≤ K * ε) :
    |μ.real {ω | X (T ω) ω ≤ x} - μ.real {ω | X 1 ω ≤ x}| ≤
      (K + 2) * Real.rpow (∫ ω, (T ω - 1) ^ 2 ∂μ) (1 / 5 : ℝ) := by
  let A : Set Ω := {ω | X (T ω) ω ≤ x}
  let B : Set Ω := {ω | X 1 ω ≤ x}
  let M := ∫ ω, (T ω - 1) ^ 2 ∂μ
  have hM : 0 ≤ M := MeasureTheory.integral_nonneg fun ω => sq_nonneg (T ω - 1)
  have hone (s : Set Ω) : μ.real s ≤ 1 := by
    simpa only [MeasureTheory.measureReal_univ_eq_one] using
      (MeasureTheory.measureReal_mono (μ := μ) (Set.subset_univ s))
  have hd : |μ.real A - μ.real B| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hone A, hone B,
      MeasureTheory.measureReal_nonneg (μ := μ) (s := A),
      MeasureTheory.measureReal_nonneg (μ := μ) (s := B)]
  have window (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
      |μ.real A - μ.real B| ≤ K * ε + M / ε ^ 4 := by
    let C : Set Ω := {ω | ∃ t : ℝ, |t - 1| ≤ ε ^ 2 ∧
        ((X t ω ≤ x ∧ x < X 1 ω) ∨ (X 1 ω ≤ x ∧ x < X t ω))}
    let D : Set Ω := {ω | ε ^ 4 ≤ (T ω - 1) ^ 2}
    have hD : μ.real D ≤ M / ε ^ 4 := by
      apply (le_div_iff₀ (pow_pos he 4)).mpr
      rw [mul_comm]
      exact MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ω => sq_nonneg (T ω - 1)) hint _
    have hfar (ω : Ω) (h : ¬ |T ω - 1| ≤ ε ^ 2) : ω ∈ D := by
      change ε ^ 4 ≤ (T ω - 1) ^ 2
      rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, ← sq_abs (T ω - 1)]
      exact pow_le_pow_left₀ (sq_nonneg ε) (le_of_lt (lt_of_not_ge h)) 2
    have hA : A ⊆ B ∪ (C ∪ D) := by
      intro ω hω
      by_cases hb : X 1 ω ≤ x
      · exact Or.inl hb
      · by_cases ht : |T ω - 1| ≤ ε ^ 2
        · exact Or.inr (Or.inl ⟨T ω, ht, Or.inl ⟨hω, lt_of_not_ge hb⟩⟩)
        · exact Or.inr (Or.inr (hfar ω ht))
    have hB : B ⊆ A ∪ (C ∪ D) := by
      intro ω hω
      by_cases ha : X (T ω) ω ≤ x
      · exact Or.inl ha
      · by_cases ht : |T ω - 1| ≤ ε ^ 2
        · exact Or.inr (Or.inl ⟨T ω, ht, Or.inr ⟨hω, lt_of_not_ge ha⟩⟩)
        · exact Or.inr (Or.inr (hfar ω ht))
    have hCD := (MeasureTheory.measureReal_union_le (μ := μ) C D).trans
      (add_le_add (hcross ε he he') hD)
    have ha := (MeasureTheory.measureReal_mono (μ := μ) hA).trans
      (MeasureTheory.measureReal_union_le _ _)
    have hb := (MeasureTheory.measureReal_mono (μ := μ) hB).trans
      (MeasureTheory.measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |μ.real A - μ.real B| ≤ (K + 2) * Real.rpow M (1 / 5 : ℝ)
  by_cases hz : M = 0
  · rw [hz]
    change _ ≤ (K + 2) * (0 : ℝ) ^ (1 / 5 : ℝ)
    rw [Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0), mul_zero]
    by_contra! h
    let ε := min (1 / 2) (|μ.real A - μ.real B| / (K + 2))
    have hep : 0 < ε := lt_min (by norm_num) (div_pos h (by linarith))
    have hw := window ε hep (min_le_left _ _)
    have heD : ε * (K + 2) ≤ |μ.real A - μ.real B| :=
      (le_div_iff₀ (by linarith : 0 < K + 2)).mp (min_le_right _ _)
    rw [hz, zero_div, add_zero] at hw
    linarith
  let ε := Real.rpow M (1 / 5 : ℝ)
  have he : 0 < ε := Real.rpow_pos_of_pos (lt_of_le_of_ne hM (Ne.symm hz)) _
  by_cases hsmall : ε ≤ 1 / 2
  · have hp : ε ^ 5 = M := by
      change (M ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = M
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
      norm_num
    have hdv : M / ε ^ 4 = ε := by
      apply (div_eq_iff (pow_ne_zero _ he.ne')).mpr
      rw [← hp]
      ring
    calc
      _ ≤ K * ε + M / ε ^ 4 := window ε he hsmall
      _ ≤ (K + 2) * ε := by rw [hdv]; linarith
  · apply hd.trans
    change 1 ≤ (K + 2) * ε
    nlinarith [mul_nonneg hK he.le]

/-- The normalized increments lie on one lattice, whose spacing can be
subdivided arbitrarily for a symmetric random-walk embedding. -/
private theorem vertexIncrement_on_lattice {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty) :
    ∃ h : ℝ, 0 < h ∧ ∀ (v : Fin n) (χ : Fin n → Fin c),
      ∃ k : ℤ, vertexIncrement H G v χ = (k : ℝ) * h := by
  classical
  let p : ℝ := 1 / (c : ℝ)
  let D := Real.sqrt (countVariance c H G)
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  let k (a b : Fin c) : ℤ := (if a = b then (c : ℤ) else 0) - 1
  have hk (a b : Fin c) : centeredColor a b = (k a b : ℝ) * p := by
    unfold centeredColor k p
    split_ifs with hab <;> push_cast <;> field_simp [hcR.ne'] <;> ring
  refine ⟨p ^ r / D, div_pos (pow_pos (div_pos one_pos hcR) _)
    (Real.sqrt_pos.mpr (countVariance_pos hr hc H G hCopies)), ?_⟩
  intro v χ
  let j (W : Finset (Fin n)) : ℤ := ∑ b : Fin c, ∏ u ∈ W, k (χ u) b
  have hkernel (S W : Finset (Fin n)) (hW : W ⊆ S) :
      copySubsetKernel S W χ = (j W : ℝ) * p ^ S.card := by
    unfold copySubsetKernel colorKernel
    simp only [hk, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.sum_mul]
    push_cast [j]
    change ((∑ b : Fin c, ∏ u ∈ W, (k (χ u) b : ℝ)) * p ^ W.card) *
      p ^ (S.card - W.card) = _
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.card_le_card hW)]
  let m (F : Copy n) (W : Finset (Fin n)) : ℤ :=
    if W.max = (v : WithBot (Fin n)) then j W else 0
  refine ⟨∑ F ∈ copies H G, ∑ W ∈ F.1.powerset.filter (fun W => 2 ≤ W.card), m F W, ?_⟩
  unfold vertexIncrement
  push_cast
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro F hF
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro W hW
  have hsubset := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
  rw [hkernel _ _ hsubset, copy_card hF]
  unfold m
  split_ifs <;> simp

/-- A function harmonic for the symmetric nearest-neighbor walk on a finite
interval is determined by its two boundary values. -/
private theorem walk_dirichlet_unique (N : ℕ) (f g : ℕ → ℝ)
    (h₀ : f 0 = g 0) (hN : f N = g N)
    (h : ∀ i : ℕ, i + 2 ≤ N →
      f (i + 2) + f i - 2 * f (i + 1) = g (i + 2) + g i - 2 * g (i + 1)) :
    ∀ i ≤ N, f i = g i := by
  have affine : ∀ i : ℕ, i ≤ N → f i - g i = (i : ℝ) * (f 1 - g 1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      obtain rfl | rfl | ⟨j, rfl⟩ : i = 0 ∨ i = 1 ∨ ∃ j, i = j + 2 := by
        rcases i with _ | i
        · exact Or.inl rfl
        rcases i with _ | j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · simp [h₀]
      · simp
      · have hj := ih j (by omega) (by omega)
        have hj' := ih (j + 1) (by omega) (by omega)
        push_cast at hj' ⊢
        linarith [h j hi]
  by_cases hn : N = 0
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h₀
  · have hend := affine N le_rfl
    rw [hN, sub_self] at hend
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    have hs : f 1 - g 1 = 0 := (mul_eq_zero.mp hend.symm).resolve_left hNr
    intro i hi
    simpa [hs, sub_eq_zero] using affine i hi

/-- First and second moments of the elapsed time for a symmetric walk between
grid boundaries, characterized by their first-step equations. Each step has
size `h` and takes time `h ^ 2`. -/
private theorem walk_exit_moments_of_recurrence (N : ℕ) (h : ℝ) (m₁ m₂ : ℕ → ℝ)
    (h₁₀ : m₁ 0 = 0) (h₁N : m₁ N = 0) (h₂₀ : m₂ 0 = 0) (h₂N : m₂ N = 0)
    (h₁ : ∀ i : ℕ, i + 2 ≤ N →
      m₁ (i + 2) + m₁ i - 2 * m₁ (i + 1) = -2 * h ^ 2)
    (h₂ : ∀ i : ℕ, i + 2 ≤ N →
      m₂ (i + 2) + m₂ i - 2 * m₂ (i + 1) = 2 * h ^ 4 - 4 * h ^ 2 * m₁ (i + 1)) :
    ∀ i ≤ N, let p := (i : ℝ) * ((N : ℝ) - i) * h ^ 2
      m₁ i = p ∧ m₂ i = p * (((N : ℝ) * h) ^ 2 + p - 2 * h ^ 2) / 3 := by
  let p (i : ℕ) : ℝ := (i : ℝ) * ((N : ℝ) - i) * h ^ 2
  let q (i : ℕ) : ℝ := p i * (((N : ℝ) * h) ^ 2 + p i - 2 * h ^ 2) / 3
  have hp : ∀ i ≤ N, m₁ i = p i := by
    apply walk_dirichlet_unique N m₁ p
    · simp [h₁₀, p]
    · simp [h₁N, p]
    · intro i hi
      rw [h₁ i hi]
      push_cast [p]
      ring
  have hq : ∀ i ≤ N, m₂ i = q i := by
    apply walk_dirichlet_unique N m₂ q
    · simp [h₂₀, q, p]
    · simp [h₂N, q, p]
    · intro i hi
      rw [h₂ i hi, hp (i + 1) (by omega)]
      push_cast [p, q]
      ring
  exact fun i hi => ⟨hp i hi, hq i hi⟩

/-- For a two-point mean-zero law on `{-a, b}`, the exit-time second moment
polynomial is bounded by five thirds of the terminal fourth moment. -/
private theorem walk_exit_second_le_fourth (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * b * ((a + b) ^ 2 + a * b - 2 * h ^ 2) / 3 ≤
      (5 / 3 : ℝ) * ((b * (-a) ^ 4 + a * b ^ 4) / (a + b)) := by
  have hs : 0 < a + b := add_pos ha hb
  have hfour : (b * (-a) ^ 4 + a * b ^ 4) / (a + b) =
      a * b * (a ^ 2 - a * b + b ^ 2) := by
    apply (div_eq_iff hs.ne').mpr
    ring
  rw [hfour]
  have hdiff : 0 ≤ a * b * (2 * (a - b) ^ 2 + h ^ 2) :=
    mul_nonneg (mul_nonneg ha.le hb.le) (by positivity)
  nlinarith

/-- First and second elapsed-time moments for a walk stopped at a boundary
or after at most `k` steps, given by conditioning on the first step. -/
private def truncatedWalkMoments (N : ℕ) (h : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 0)
  | _ + 1, 0 => (0, 0)
  | k + 1, i + 1 =>
    if i + 1 < N then
      let a := truncatedWalkMoments N h k i
      let b := truncatedWalkMoments N h k (i + 2)
      let m := (a.1 + b.1) / 2
      (h ^ 2 + m, h ^ 4 + 2 * h ^ 2 * m + (a.2 + b.2) / 2)
    else (0, 0)

private theorem truncatedWalkMoments_tendsto (N : ℕ) (h : ℝ) (i : ℕ) (hi : i ≤ N) :
    let p := (i : ℝ) * ((N : ℝ) - i) * h ^ 2
    Tendsto (fun k => (truncatedWalkMoments N h k i).1) atTop (𝓝 p) ∧
      Tendsto (fun k => (truncatedWalkMoments N h k i).2) atTop
        (𝓝 (p * (((N : ℝ) * h) ^ 2 + p - 2 * h ^ 2) / 3)) := by
  let M := truncatedWalkMoments N h
  let p (j : ℕ) : ℝ := (j : ℝ) * ((N : ℝ) - j) * h ^ 2
  let q (j : ℕ) : ℝ := p j * (((N : ℝ) * h) ^ 2 + p j - 2 * h ^ 2) / 3
  have hp (j : ℕ) (hj : j ≤ N) : 0 ≤ p j := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hj)))
      (sq_nonneg _)
  have hq (j : ℕ) (hj : j ≤ N) : 0 ≤ q j := by
    by_cases hNj : 2 ≤ N
    · have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hNj
      have HH : 0 ≤ ((N : ℝ) * h) ^ 2 - 2 * h ^ 2 := by
        have := mul_nonneg (show 0 ≤ (N : ℝ) ^ 2 - 2 by nlinarith) (sq_nonneg h)
        nlinarith
      exact div_nonneg (mul_nonneg (hp j hj) (by linarith [hp j hj])) (by norm_num)
    · have hj' : j = 0 ∨ j = N := by omega
      rcases hj' with rfl | rfl <;> simp [q, p]
  have hpstep (j : ℕ) : p (j + 1) = h ^ 2 + (p j + p (j + 2)) / 2 := by
    push_cast [p]
    ring
  have hqstep (j : ℕ) : q (j + 1) =
      h ^ 4 + 2 * h ^ 2 * ((p j + p (j + 2)) / 2) + (q j + q (j + 2)) / 2 := by
    push_cast [q, p]
    ring
  have hstep (k j : ℕ) (hj : j + 1 < N) :
      M (k + 1) (j + 1) =
        (h ^ 2 + ((M k j).1 + (M k (j + 2)).1) / 2,
         h ^ 4 + 2 * h ^ 2 * (((M k j).1 + (M k (j + 2)).1) / 2) +
           ((M k j).2 + (M k (j + 2)).2) / 2) := by
    change (if j + 1 < N then _ else _) = _
    rw [if_pos hj]
  have hmono (k : ℕ) : ∀ j : ℕ, (M k j).1 ≤ (M (k + 1) j).1 ∧
      (M k j).2 ≤ (M (k + 1) j).2 := by
    induction k with
    | zero =>
      intro j
      cases j with
      | zero => simp [M, truncatedWalkMoments]
      | succ j =>
        by_cases hj : j + 1 < N <;> simp [M, truncatedWalkMoments, hj, sq_nonneg] <;> positivity
    | succ k ih =>
      intro j
      cases j with
      | zero => simp [M, truncatedWalkMoments]
      | succ j =>
        by_cases hj : j + 1 < N
        · have ha := ih j
          have hb := ih (j + 2)
          have hm : ((M k j).1 + (M k (j + 2)).1) / 2 ≤
              ((M (k + 1) j).1 + (M (k + 1) (j + 2)).1) / 2 := by
            linarith [ha.1, hb.1]
          have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * h ^ 2 by positivity)
          rw [hstep (k + 1) j hj, hstep k j hj]
          dsimp only
          exact ⟨by linarith, by linarith [ha.2, hb.2]⟩
        · simp [M, truncatedWalkMoments, hj]
  have hbound (k : ℕ) : ∀ j ≤ N, (M k j).1 ≤ p j ∧ (M k j).2 ≤ q j := by
    induction k with
    | zero => exact fun j hj => ⟨hp j hj, hq j hj⟩
    | succ k ih =>
      intro j hj
      cases j with
      | zero => simp [M, truncatedWalkMoments, p, q]
      | succ j =>
        by_cases hh : j + 1 < N
        · rw [hstep k j hh, hpstep j, hqstep j]
          have ha := ih j (by omega)
          have hb := ih (j + 2) (by omega)
          have hm : ((M k j).1 + (M k (j + 2)).1) / 2 ≤ (p j + p (j + 2)) / 2 := by
            linarith [ha.1, hb.1]
          have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * h ^ 2 by positivity)
          exact ⟨by dsimp; linarith, by dsimp; linarith [ha.2, hb.2]⟩
        · have he : j + 1 = N := by omega
          simp [M, truncatedWalkMoments, hh, p, q, ← he]
  let u (j : ℕ) := ⨆ k, (M k j).1
  let v (j : ℕ) := ⨆ k, (M k j).2
  have hu (j : ℕ) (hj : j ≤ N) : Tendsto (fun k => (M k j).1) atTop (𝓝 (u j)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => (hmono k j).1)
      ⟨p j, fun _ ⟨k, hk⟩ => hk ▸ (hbound k j hj).1⟩
  have hv (j : ℕ) (hj : j ≤ N) : Tendsto (fun k => (M k j).2) atTop (𝓝 (v j)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => (hmono k j).2)
      ⟨q j, fun _ ⟨k, hk⟩ => hk ▸ (hbound k j hj).2⟩
  have hzero (k : ℕ) : M k 0 = (0, 0) := by cases k <;> rfl
  have hlast (k : ℕ) : M k N = (0, 0) := by
    cases k with
    | zero => rfl
    | succ k => cases N <;> simp [M, truncatedWalkMoments]
  have hu₀ : u 0 = 0 := by simp [u, hzero]
  have huN : u N = 0 := by simp [u, hlast]
  have hv₀ : v 0 = 0 := by simp [v, hzero]
  have hvN : v N = 0 := by simp [v, hlast]
  have hshift : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hurec (j : ℕ) (hj : j + 2 ≤ N) :
      u (j + 2) + u j - 2 * u (j + 1) = -2 * h ^ 2 := by
    have H := (hu (j + 1) (by omega)).comp hshift
    have H' : Tendsto (fun k => (M (k + 1) (j + 1)).1) atTop
        (𝓝 (h ^ 2 + (u j + u (j + 2)) / 2)) := by
      simpa only [hstep _ _ (show j + 1 < N by omega)] using
        (tendsto_const_nhds.add (((hu j (by omega)).add (hu (j + 2) hj)).div_const 2) :
          Tendsto (fun k => h ^ 2 + ((M k j).1 + (M k (j + 2)).1) / 2) atTop _)
    linarith [tendsto_nhds_unique H H']
  have hvrec (j : ℕ) (hj : j + 2 ≤ N) :
      v (j + 2) + v j - 2 * v (j + 1) = 2 * h ^ 4 - 4 * h ^ 2 * u (j + 1) := by
    have H := (hv (j + 1) (by omega)).comp hshift
    have H' : Tendsto (fun k => (M (k + 1) (j + 1)).2) atTop
        (𝓝 (h ^ 4 + 2 * h ^ 2 * ((u j + u (j + 2)) / 2) + (v j + v (j + 2)) / 2)) := by
      simpa only [hstep _ _ (show j + 1 < N by omega)] using
        ((tendsto_const_nhds.add
          (tendsto_const_nhds.mul (((hu j (by omega)).add (hu (j + 2) hj)).div_const 2))).add
            (((hv j (by omega)).add (hv (j + 2) hj)).div_const 2) :
          Tendsto (fun k => h ^ 4 + 2 * h ^ 2 * (((M k j).1 + (M k (j + 2)).1) / 2) +
            ((M k j).2 + (M k (j + 2)).2) / 2) atTop _)
    have hu' : (u j + u (j + 2)) / 2 = u (j + 1) - h ^ 2 := by linarith [hurec j hj]
    rw [hu'] at H'
    nlinarith [tendsto_nhds_unique H H']
  obtain ⟨hui, hvi⟩ := walk_exit_moments_of_recurrence N h u v hu₀ huN hv₀ hvN hurec hvrec i hi
  exact ⟨hui ▸ hu i hi, hvi ▸ hv i hi⟩

/-- The elapsed time on a fair-step path, capped at the length of the path. -/
private def cappedWalkTime (N : ℕ) (h : ℝ) : (k : ℕ) → ℕ → (Fin k → Bool) → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | k + 1, i + 1, ω =>
    if i + 1 < N then h ^ 2 + cappedWalkTime N h k (if ω 0 then i + 2 else i) (Fin.tail ω)
    else 0

private def fairPathAverage {k : ℕ} (f : (Fin k → Bool) → ℝ) : ℝ :=
  (∑ ω, f ω) / (2 : ℝ) ^ k

private theorem fairPathAverage_cons {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    fairPathAverage f =
      (fairPathAverage (fun ω => f (Fin.cons false ω)) +
       fairPathAverage (fun ω => f (Fin.cons true ω))) / 2 := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => Bool)
  unfold fairPathAverage
  rw [← Fintype.sum_equiv e (fun p : Bool × (Fin k → Bool) => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  ring

private theorem fairPathAverage_add {k : ℕ} (f g : (Fin k → Bool) → ℝ) :
    fairPathAverage (fun ω => f ω + g ω) = fairPathAverage f + fairPathAverage g := by
  simp only [fairPathAverage, Finset.sum_add_distrib, add_div]

private theorem fairPathAverage_mul {k : ℕ} (a : ℝ) (f : (Fin k → Bool) → ℝ) :
    fairPathAverage (fun ω => a * f ω) = a * fairPathAverage f := by
  simp only [fairPathAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem fairPathAverage_const {k : ℕ} (a : ℝ) :
    fairPathAverage (k := k) (fun _ => a) = a := by
  classical
  simp only [fairPathAverage, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private theorem truncatedWalkMoments_eq_pathAverage (N : ℕ) (h : ℝ) (k i : ℕ) :
    truncatedWalkMoments N h k i =
      (fairPathAverage (cappedWalkTime N h k i),
       fairPathAverage (fun ω => cappedWalkTime N h k i ω ^ 2)) := by
  induction k generalizing i with
  | zero => simp [truncatedWalkMoments, cappedWalkTime, fairPathAverage_const]
  | succ k ih =>
    cases i with
    | zero => simp [truncatedWalkMoments, cappedWalkTime, fairPathAverage_const]
    | succ i =>
      by_cases hi : i + 1 < N
      · have hfalse (ω : Fin k → Bool) :
            cappedWalkTime N h (k + 1) (i + 1) (Fin.cons false ω) =
              h ^ 2 + cappedWalkTime N h k i ω := by
          simp [cappedWalkTime, hi]
        have htrue (ω : Fin k → Bool) :
            cappedWalkTime N h (k + 1) (i + 1) (Fin.cons true ω) =
              h ^ 2 + cappedWalkTime N h k (i + 2) ω := by
          simp [cappedWalkTime, hi]
        have hsquare (a : ℝ) : (h ^ 2 + a) ^ 2 = (h ^ 4 + (2 * h ^ 2) * a) + a ^ 2 := by ring
        simp only [truncatedWalkMoments, if_pos hi, ih i, ih (i + 2)]
        apply Prod.ext
        · rw [fairPathAverage_cons]
          simp only [hfalse, htrue, fairPathAverage_add, fairPathAverage_const]
          ring
        · change _ = fairPathAverage (fun ω => cappedWalkTime N h (k + 1) (i + 1) ω ^ 2)
          rw [fairPathAverage_cons (fun ω => cappedWalkTime N h (k + 1) (i + 1) ω ^ 2)]
          simp only [hfalse, htrue, hsquare, fairPathAverage_add, fairPathAverage_mul,
            fairPathAverage_const]
          ring
      · simp [truncatedWalkMoments, cappedWalkTime, hi, fairPathAverage_const]

/-- Position at the first boundary hit or at the end of the supplied path. -/
private def cappedWalkPosition (N : ℕ) : (k : ℕ) → ℕ → (Fin k → Bool) → ℕ
  | 0, i, _ => i
  | _ + 1, 0, _ => 0
  | k + 1, i + 1, ω =>
    if i + 1 < N then cappedWalkPosition N k (if ω 0 then i + 2 else i) (Fin.tail ω)
    else i + 1

private theorem fairPathAverage_mono {k : ℕ} {f g : (Fin k → Bool) → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : fairPathAverage f ≤ fairPathAverage g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private theorem cappedWalkPosition_le (N k i : ℕ) (hi : i ≤ N) (ω : Fin k → Bool) :
    cappedWalkPosition N k i ω ≤ N := by
  induction k generalizing i with
  | zero => exact hi
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkPosition]
    | succ i =>
      by_cases hh : i + 1 < N
      · rw [cappedWalkPosition, if_pos hh]
        apply ih
        split <;> omega
      · simpa [cappedWalkPosition, hh] using hi

private theorem cappedWalkPosition_mean (N k i : ℕ) (hi : i ≤ N) :
    fairPathAverage (fun ω => (cappedWalkPosition N k i ω : ℝ)) = i := by
  induction k generalizing i with
  | zero => simp [cappedWalkPosition, fairPathAverage_const]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkPosition, fairPathAverage_const]
    | succ i =>
      by_cases hh : i + 1 < N
      · rw [fairPathAverage_cons]
        have hf : (fun ω : Fin k → Bool =>
            (cappedWalkPosition N (k + 1) (i + 1) (Fin.cons false ω) : ℝ)) =
            fun ω => (cappedWalkPosition N k i ω : ℝ) := by
          funext ω
          simp [cappedWalkPosition, hh]
        have ht : (fun ω : Fin k → Bool =>
            (cappedWalkPosition N (k + 1) (i + 1) (Fin.cons true ω) : ℝ)) =
            fun ω => (cappedWalkPosition N k (i + 2) ω : ℝ) := by
          funext ω
          simp [cappedWalkPosition, hh]
        rw [hf, ht, ih i (by omega), ih (i + 2) (by omega)]
        push_cast
        ring
      · simp [cappedWalkPosition, hh, fairPathAverage_const]

private theorem cappedWalkTime_eq_cap_of_interior (N k i : ℕ) (ω : Fin k → Bool)
    (h₀ : 0 < cappedWalkPosition N k i ω) (hN : cappedWalkPosition N k i ω < N) :
    cappedWalkTime N 1 k i ω = k := by
  induction k generalizing i with
  | zero => simp [cappedWalkTime]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkPosition] at h₀
    | succ i =>
      by_cases hh : i + 1 < N
      · simp only [cappedWalkPosition, if_pos hh] at h₀ hN
        simp only [cappedWalkTime, if_pos hh, ih _ _ h₀ hN, one_pow, Nat.cast_succ]
        ring
      · simp [cappedWalkPosition, hh] at hN

private theorem cappedWalkTime_nonneg (N k i : ℕ) (ω : Fin k → Bool) :
    0 ≤ cappedWalkTime N 1 k i ω := by
  induction k generalizing i with
  | zero => simp [cappedWalkTime]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkTime]
    | succ i =>
      by_cases hi : i + 1 < N
      · simp only [cappedWalkTime, if_pos hi, one_pow]
        exact add_nonneg zero_le_one (ih _ _)
      · simp [cappedWalkTime, hi]

/-- For a symmetric walk starting at `i` between `0` and `N`, the probability
of exiting at each barrier converges as the step cap increases. -/
private theorem cappedWalkPosition_boundary_tendsto (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) :
    Tendsto (fun k => fairPathAverage (fun ω =>
      if cappedWalkPosition N k i ω = N then (1 : ℝ) else 0))
      atTop (𝓝 ((i : ℝ) / (N : ℝ))) ∧
    Tendsto (fun k => fairPathAverage (fun ω =>
      if cappedWalkPosition N k i ω = 0 then (1 : ℝ) else 0))
      atTop (𝓝 (1 - (i : ℝ) / (N : ℝ))) := by
  let R (k : ℕ) (ω : Fin k → Bool) : ℝ := if cappedWalkPosition N k i ω = N then 1 else 0
  let I (k : ℕ) (ω : Fin k → Bool) : ℝ :=
    if 0 < cappedWalkPosition N k i ω ∧ cappedWalkPosition N k i ω < N then 1 else 0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hb (k : ℕ) :
      0 ≤ (i : ℝ) / N - fairPathAverage (R k) ∧
        (i : ℝ) / N - fairPathAverage (R k) ≤ fairPathAverage (I k) := by
    have hlo := fairPathAverage_mono
      (f := fun ω => (N : ℝ) * R k ω)
      (g := fun ω => (cappedWalkPosition N k i ω : ℝ)) (fun ω => by
        dsimp only [R]
        split <;> rename_i hh
        · rw [hh]; simp
        · simp)
    have hhi := fairPathAverage_mono
      (f := fun ω => (cappedWalkPosition N k i ω : ℝ))
      (g := fun ω => (N : ℝ) * (R k ω + I k ω)) (fun ω => by
        have hp := cappedWalkPosition_le N k i hi ω
        by_cases hr : cappedWalkPosition N k i ω = N
        · simp [R, I, hr]
        · by_cases hz : cappedWalkPosition N k i ω = 0
          · simp [R, I, hr, hz, (Nat.ne_of_gt hN).symm]
          · have hh : 0 < cappedWalkPosition N k i ω ∧ cappedWalkPosition N k i ω < N :=
              ⟨by omega, by omega⟩
            simpa [R, I, hr, hh] using hp)
    simp only [fairPathAverage_mul, fairPathAverage_add, cappedWalkPosition_mean N k i hi]
      at hlo hhi
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ hNR).mpr (by linarith)), ?_⟩
    have he := (div_le_iff₀ hNR).mpr (show (i : ℝ) ≤
      (fairPathAverage (R k) + fairPathAverage (I k)) * N by linarith)
    linarith
  have hcap (k : ℕ) (hk : 0 < k) :
      fairPathAverage (I k) ≤ (truncatedWalkMoments N 1 k i).1 / k := by
    have h := fairPathAverage_mono (f := fun ω => (k : ℝ) * I k ω)
      (g := cappedWalkTime N 1 k i) (fun ω => by
        dsimp only [I]
        split
        · next hh => simp [cappedWalkTime_eq_cap_of_interior N k i ω hh.1 hh.2]
        · simp [cappedWalkTime_nonneg])
    rw [fairPathAverage_mul, ← show (truncatedWalkMoments N 1 k i).1 =
      fairPathAverage (cappedWalkTime N 1 k i) from congrArg Prod.fst
        (truncatedWalkMoments_eq_pathAverage N 1 k i)] at h
    exact (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr (by linarith)
  have hlim : Tendsto (fun k : ℕ => (truncatedWalkMoments N 1 k i).1 / k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (truncatedWalkMoments_tendsto N 1 i hi).1.mul tendsto_inverse_atTop_nhds_zero_nat
  have herr : Tendsto (fun k => (i : ℝ) / N - fairPathAverage (R k)) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun k => (hb k).1) _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (hb k).2.trans (hcap k hk)
  have hright : Tendsto (fun k => fairPathAverage (R k)) atTop (𝓝 ((i : ℝ) / N)) := by
    simpa using (tendsto_const_nhds (x := (i : ℝ) / N)).sub herr
  have hinterior : Tendsto (fun k => fairPathAverage (I k)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hlim
    · exact Filter.Eventually.of_forall fun k => (hb k).1.trans (hb k).2
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      exact hcap k hk
  refine ⟨hright, ?_⟩
  have hpartition (k : ℕ) : fairPathAverage
      (fun ω => if cappedWalkPosition N k i ω = 0 then (1 : ℝ) else 0) =
      1 - (fairPathAverage (R k) + fairPathAverage (I k)) := by
    have he (ω : Fin k → Bool) : (if cappedWalkPosition N k i ω = 0 then (1 : ℝ) else 0) +
        (R k ω + I k ω) = 1 := by
      have hp := cappedWalkPosition_le N k i hi ω
      by_cases hz : cappedWalkPosition N k i ω = 0
      · simp [hz, R, I, (Nat.ne_of_gt hN).symm]
      · by_cases hr : cappedWalkPosition N k i ω = N
        · simp [hz, hr, R, I, Nat.ne_of_gt hN]
        · have hh : 0 < cappedWalkPosition N k i ω ∧ cappedWalkPosition N k i ω < N :=
            ⟨by omega, by omega⟩
          simp [hz, hr, hh, R, I]
    have H := congrArg fairPathAverage (funext he)
    simp only [fairPathAverage_add, fairPathAverage_const] at H
    linarith
  simpa only [← hpartition, add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hright.add hinterior)

private theorem fairPathAverage_prefix (l k : ℕ) (g : (Fin l → Bool) → ℝ) :
    fairPathAverage (fun ω : Fin (l + k) → Bool => g (fun j => ω (Fin.castAdd k j))) =
      fairPathAverage g := by
  classical
  let e : ((Fin l → Bool) × (Fin k → Bool)) ≃ (Fin (l + k) → Bool) := Fin.appendEquiv l k
  unfold fairPathAverage
  rw [← Fintype.sum_equiv e (fun p => g p.1) _ (fun p => by
    apply congrArg g
    funext j
    exact (Fin.append_left p.1 p.2 j).symm), Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum, pow_add]
  have h : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h]
  ring

/-- Run a walk for up to `k` steps and retain the next `l` unused steps.
The input holds enough steps even if the walk runs until the cap. -/
private def cappedWalkRestart (N l : ℕ) :
    (k : ℕ) → ℕ → (Fin (l + k) → Bool) → (ℕ × ℝ) × (Fin l → Bool)
  | 0, i, ω => ((i, 0), fun j => ω (Fin.castAdd 0 j))
  | k + 1, 0, ω => ((0, 0), fun j => ω (Fin.castAdd (k + 1) j))
  | k + 1, i + 1, ω =>
    if i + 1 < N then
      let result := cappedWalkRestart N l k (if ω 0 then i + 2 else i) (Fin.tail ω)
      ((result.1.1, 1 + result.1.2), result.2)
    else ((i + 1, 0), fun j => ω (Fin.castAdd (k + 1) j))

/-- The unused steps immediately after the capped exit are fair and
independent of the exit information. The state records both endpoint and
elapsed steps, so the factorization applies to functions of either. -/
private theorem cappedWalkRestart_average (N l k i : ℕ) (f : ℕ → ℝ → ℝ)
    (g : (Fin l → Bool) → ℝ) :
    fairPathAverage (fun ω =>
      f (cappedWalkRestart N l k i ω).1.1 (cappedWalkRestart N l k i ω).1.2 *
        g (cappedWalkRestart N l k i ω).2) =
      fairPathAverage (fun ω => f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω)) * fairPathAverage g := by
  induction k generalizing i f with
  | zero =>
    simp only [cappedWalkRestart, cappedWalkPosition, cappedWalkTime, fairPathAverage_mul,
      fairPathAverage_const, fairPathAverage_prefix]
  | succ k ih =>
    cases i with
    | zero =>
      simp only [cappedWalkRestart, cappedWalkPosition, cappedWalkTime, fairPathAverage_mul,
        fairPathAverage_const, fairPathAverage_prefix]
    | succ i =>
      by_cases hi : i + 1 < N
      · rw [fairPathAverage_cons (k := l + k),
          fairPathAverage_cons (fun ω => f (cappedWalkPosition N (k + 1) (i + 1) ω) (cappedWalkTime N 1 (k + 1) (i + 1) ω))]
        simp only [cappedWalkRestart, cappedWalkPosition, cappedWalkTime, if_pos hi,
          Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, if_false, if_true, one_pow]
        rw [ih i (fun j t => f j (1 + t)), ih (i + 2) (fun j t => f j (1 + t))]
        ring
      · simp only [cappedWalkRestart, cappedWalkPosition, cappedWalkTime, if_neg hi,
          fairPathAverage_mul, fairPathAverage_const, fairPathAverage_prefix]

/-- For a pair of opposite lattice values, the capped walk approximates the
centered two-point law. Its limiting mean duration is the second moment of
that law, and the second duration moment is controlled by the fourth moment. -/
private theorem cappedWalk_pair_limits {ι : Type*} (lo hi : ι)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : ℝ) (hh : 0 < h) :
    let A := (a : ℝ) * h
    let B := (b : ℝ) * h
    let q := A * B * ((A + B) ^ 2 + A * B - 2 * h ^ 2) / 3
    (∀ f : ι → ℝ, Tendsto (fun k => fairPathAverage (fun ω =>
      f (if cappedWalkPosition (a + b) k a ω = a + b then hi else lo)))
        atTop (𝓝 ((B * f lo + A * f hi) / (A + B)))) ∧
    Tendsto (fun k => fairPathAverage (cappedWalkTime (a + b) h k a))
      atTop (𝓝 ((B * (-A) ^ 2 + A * B ^ 2) / (A + B))) ∧
    Tendsto (fun k => fairPathAverage (fun ω => cappedWalkTime (a + b) h k a ω ^ 2))
      atTop (𝓝 q) ∧
    q ≤ (5 / 3 : ℝ) * ((B * (-A) ^ 4 + A * B ^ 4) / (A + B)) := by
  let A := (a : ℝ) * h
  let B := (b : ℝ) * h
  let q := A * B * ((A + B) ^ 2 + A * B - 2 * h ^ 2) / 3
  have haR : 0 < A := mul_pos (by exact_mod_cast ha) hh
  have hbR : 0 < B := mul_pos (by exact_mod_cast hb) hh
  have hsum : 0 < A + B := add_pos haR hbR
  have hab : a ≤ a + b := by omega
  have hN : 0 < a + b := by omega
  have hN' : (0 : ℝ) < (a : ℝ) + b := by
    exact add_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hright : (a : ℝ) / ((a + b : ℕ) : ℝ) = A / (A + B) := by
    dsimp only [A, B]
    push_cast
    field_simp [hN'.ne', hsum.ne']
    <;> ring
  have hvar : (B * (-A) ^ 2 + A * B ^ 2) / (A + B) = A * B := by
    apply (div_eq_iff hsum.ne').mpr
    ring
  have hp : (a : ℝ) * (((a + b : ℕ) : ℝ) - a) * h ^ 2 = A * B := by
    push_cast [A, B]
    ring
  have hwidth : ((a + b : ℕ) : ℝ) * h = A + B := by
    push_cast [A, B]
    ring
  refine ⟨?_, ?_, ?_, walk_exit_second_le_fourth A B h haR hbR⟩
  · intro f
    have H := (cappedWalkPosition_boundary_tendsto (a + b) a hN hab).1
    rw [hright] at H
    have htest (k : ℕ) : fairPathAverage (fun ω =>
        f (if cappedWalkPosition (a + b) k a ω = a + b then hi else lo)) =
        f lo + (f hi - f lo) * fairPathAverage (fun ω =>
          if cappedWalkPosition (a + b) k a ω = a + b then (1 : ℝ) else 0) := by
      have he (ω : Fin k → Bool) :
          f (if cappedWalkPosition (a + b) k a ω = a + b then hi else lo) =
          f lo + (f hi - f lo) *
            (if cappedWalkPosition (a + b) k a ω = a + b then (1 : ℝ) else 0) := by
        split <;> simp_all
      simp only [he, fairPathAverage_add, fairPathAverage_mul, fairPathAverage_const]
    have htarget : f lo + (f hi - f lo) * (A / (A + B)) =
        (B * f lo + A * f hi) / (A + B) := by
      field_simp [hsum.ne']
      <;> ring
    simpa only [← htest, htarget] using
      (tendsto_const_nhds (x := f lo)).add ((tendsto_const_nhds (x := f hi - f lo)).mul H)
  · have H := (truncatedWalkMoments_tendsto (a + b) h a hab).1
    rw [hp, ← hvar] at H
    simpa only [truncatedWalkMoments_eq_pathAverage] using H
  · have H := (truncatedWalkMoments_tendsto (a + b) h a hab).2
    rw [hp, hwidth] at H
    simpa only [truncatedWalkMoments_eq_pathAverage, q] using H

/-- Mix the positive-negative two-barrier walks and the zero-duration
outcomes. The weights in this statement are unnormalized, so each label
has limiting mass one. -/
private theorem cappedWalk_centeredLaw_limits {ι : Type*} [Fintype ι] (z : ι → ℤ)
    (h : ℝ) (hh : 0 < h) (hz : ∑ i, (z i : ℝ) * h = 0) :
    let x := fun i => (z i : ℝ) * h
    let P := Finset.univ.filter (fun i => 0 < x i)
    let N := Finset.univ.filter (fun i => x i < 0)
    let Z := Finset.univ.filter (fun i => x i = 0)
    let a := fun j => (-z j).toNat
    let b := fun i => (z i).toNat
    ∃ w : ι → ι → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ f : ι → ℝ, Tendsto (fun k =>
        (∑ i ∈ Z, f i) + ∑ i ∈ P, ∑ j ∈ N, w i j * fairPathAverage (fun ω =>
          f (if cappedWalkPosition (a j + b i) k (a j) ω = a j + b i then i else j)))
        atTop (𝓝 (∑ i, f i))) ∧
      Tendsto (fun k => ∑ i ∈ P, ∑ j ∈ N, w i j *
        fairPathAverage (cappedWalkTime (a j + b i) h k (a j)))
        atTop (𝓝 (∑ i, x i ^ 2)) ∧
      ∃ q : ℝ, q ≤ (5 / 3 : ℝ) * (∑ i, x i ^ 4) ∧
        Tendsto (fun k => ∑ i ∈ P, ∑ j ∈ N, w i j *
          fairPathAverage (fun ω => cappedWalkTime (a j + b i) h k (a j) ω ^ 2))
          atTop (𝓝 q) := by
  classical
  dsimp only
  let x := fun i => (z i : ℝ) * h
  let P := Finset.univ.filter (fun i => 0 < x i)
  let N := Finset.univ.filter (fun i => x i < 0)
  let Z := Finset.univ.filter (fun i => x i = 0)
  let a := fun j => (-z j).toNat
  let b := fun i => (z i).toNat
  let Q := fun i j => (-x j) * x i * ((-x j + x i) ^ 2 + (-x j) * x i - 2 * h ^ 2) / 3
  by_cases hpos : ∃ i, 0 < z i
  rotate_left
  · have hnonpos (i : ι) : x i ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (le_of_not_gt (fun hi => hpos ⟨i, hi⟩) : z i ≤ 0)) hh.le
    have hzero (i : ι) : x i = 0 := by
      apply le_antisymm (hnonpos i)
      have hs : (∑ j, -x j) = 0 := by rw [Finset.sum_neg_distrib, hz, neg_zero]
      have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => neg_nonneg.mpr (hnonpos j))
        (Finset.mem_univ i)
      linarith
    have hz' (i : ι) : (z i : ℝ) * h = 0 := hzero i
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, 0, ?_, ?_⟩
    · intro f
      simpa [hz'] using (tendsto_const_nhds (x := ∑ i, f i) (f := (atTop : Filter ℕ)))
    · simpa [hz'] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    · simp [hz']
    · simpa [hz'] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  obtain ⟨w, hw, hmix⟩ := centeredFiniteLaw_pair_mixture x hz (by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, mul_pos (by exact_mod_cast hi) hh⟩)
  have hpair (i) (hi : i ∈ P) (j) (hj : j ∈ N) :
      (∀ f : ι → ℝ, Tendsto (fun k => fairPathAverage (fun ω =>
        f (if cappedWalkPosition (a j + b i) k (a j) ω = a j + b i then i else j)))
          atTop (𝓝 ((-x j * f i + x i * f j) / (x i - x j)))) ∧
      Tendsto (fun k => fairPathAverage (cappedWalkTime (a j + b i) h k (a j)))
        atTop (𝓝 ((-x j * x i ^ 2 + x i * x j ^ 2) / (x i - x j))) ∧
      Tendsto (fun k => fairPathAverage (fun ω => cappedWalkTime (a j + b i) h k (a j) ω ^ 2))
        atTop (𝓝 (Q i j)) ∧
      Q i j ≤ (5 / 3 : ℝ) * ((-x j * x i ^ 4 + x i * x j ^ 4) / (x i - x j)) := by
    have hi' : 0 < z i := by
      have hxi : 0 < x i := (Finset.mem_filter.mp hi).2
      exact_mod_cast (pos_of_mul_pos_left hxi hh.le : 0 < (z i : ℝ))
    have hj' : z j < 0 := by
      have hxj : x j < 0 := (Finset.mem_filter.mp hj).2
      exact_mod_cast (neg_of_mul_neg_left hxj hh.le : (z j : ℝ) < 0)
    have ha : 0 < a j := by
      change 0 < (-z j).toNat
      omega
    have hb : 0 < b i := by
      change 0 < (z i).toNat
      omega
    have heA : (a j : ℝ) * h = -x j := by
      have he : (a j : ℤ) = -z j := Int.toNat_of_nonneg (by omega)
      dsimp only [x]
      rw [← Int.cast_natCast, he, Int.cast_neg, neg_mul]
    have heB : (b i : ℝ) * h = x i := by
      have he : (b i : ℤ) = z i := Int.toNat_of_nonneg hi'.le
      dsimp only [x]
      rw [← Int.cast_natCast, he]
    have H := cappedWalk_pair_limits j i (a j) (b i) ha hb h hh
    dsimp only at H
    rw [heA, heB] at H
    simpa only [Q, neg_neg, add_comm, sub_eq_add_neg] using H
  have hsum (f : ι → ℝ) :
      ∑ i, f i = (∑ i ∈ Z, f i) +
        ∑ i ∈ P, ∑ j ∈ N, w i j * ((-x j * f i + x i * f j) / (x i - x j)) := hmix f
  have hzero (d : ℕ) (hd : d ≠ 0) : ∑ i ∈ Z, x i ^ d = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [(Finset.mem_filter.mp hi).2, zero_pow hd]
  refine ⟨w, hw, ?_, ?_, ∑ i ∈ P, ∑ j ∈ N, w i j * Q i j, ?_, ?_⟩
  · intro f
    rw [hsum f]
    exact tendsto_const_nhds.add (tendsto_finset_sum P fun i hi =>
      tendsto_finset_sum N fun j hj => tendsto_const_nhds.mul ((hpair i hi j hj).1 f))
  · rw [hsum (fun i => x i ^ 2), hzero 2 (by decide), zero_add]
    exact tendsto_finset_sum P fun i hi => tendsto_finset_sum N fun j hj =>
      tendsto_const_nhds.mul (hpair i hi j hj).2.1
  · rw [hsum (fun i => x i ^ 4), hzero 4 (by decide), zero_add, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      w i j * Q i j ≤ w i j * ((5 / 3 : ℝ) * ((-x j * x i ^ 4 + x i * x j ^ 4) / (x i - x j))) :=
        mul_le_mul_of_nonneg_left (hpair i hi j hj).2.2.2 (hw i j)
      _ = _ := by ring
  · exact tendsto_finset_sum P fun i hi => tendsto_finset_sum N fun j hj =>
      tendsto_const_nhds.mul (hpair i hi j hj).2.2.1

/-- Use one lattice for all conditional increment laws. Its integer
coordinates depend only on the colors revealed strictly before the
current vertex, and every coordinate law is centered. -/
private theorem conditionalVertexIncrement_lattice {r n c : ℕ}
    (hr : 2 ≤ r) (hc : 2 ≤ c) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hCopies : (copies H G).Nonempty) :
    ∃ h : ℝ, 0 < h ∧ ∀ m : ℕ,
      ∃ z : Fin n → (Fin n → Fin c) → Fin c → ℤ,
        (∀ v χ a, vertexIncrement H G v (Function.update χ v a) =
          (z v χ a : ℝ) * (h / (m + 1 : ℝ))) ∧
        (∀ v χ ψ, (∀ w < v, χ w = ψ w) → ∀ a, z v χ a = z v ψ a) ∧
        (∀ v χ, ∑ a, z v χ a = 0) := by
  classical
  obtain ⟨h, hh, hlat⟩ := vertexIncrement_on_lattice hr hc H G hCopies
  choose u hu using hlat
  refine ⟨h, hh, fun m => ?_⟩
  let z (v : Fin n) (χ : Fin n → Fin c) (a : Fin c) : ℤ :=
    u v (Function.update χ v a) * ((m : ℤ) + 1)
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hh' : 0 < h / ((m : ℝ) + 1) := div_pos hh hm
  have hrepr (v : Fin n) (χ : Fin n → Fin c) (a : Fin c) :
      vertexIncrement H G v (Function.update χ v a) =
        (z v χ a : ℝ) * (h / (m + 1 : ℝ)) := by
    rw [hu]
    push_cast [z]
    field_simp [hm.ne']
    ring
  refine ⟨z, hrepr, ?_, ?_⟩
  · intro v χ ψ hp a
    have he := vertexIncrement_eq_of_prefix H G v
      (χ := Function.update χ v a) (ψ := Function.update ψ v a) (fun w hw => by
        by_cases hw' : w = v
        · subst w
          simp
        · simp only [Function.update_of_ne hw', hp w (lt_of_le_of_ne hw hw')])
    rw [hrepr, hrepr] at he
    exact_mod_cast (mul_right_cancel₀ hh'.ne' he)
  · intro v χ
    have Hsum := sum_update_vertexIncrement H G v χ
    simp only [hrepr, ← Finset.sum_mul] at Hsum
    have hcast : (∑ a : Fin c, (z v χ a : ℝ)) = 0 :=
      (mul_eq_zero.mp Hsum).resolve_right hh'.ne'
    exact_mod_cast hcast

/-- A product of conditional color weights is normalized if each kernel
is normalized and depends only on previously chosen colors. -/
private theorem colorKernel_product_sum_one {n c : ℕ} (hc : 0 < c)
    (K : Fin n → (Fin n → Fin c) → Fin c → ℝ)
    (hK : ∀ v χ ψ, (∀ w < v, χ w = ψ w) → ∀ a, K v χ a = K v ψ a)
    (hprob : ∀ v χ, ∑ a, K v χ a = 1) :
    (∑ χ : Fin n → Fin c, ∏ v, K v χ (χ v)) = 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin c)
    rw [← Fintype.sum_equiv e (fun p : Fin c × (Fin n → Fin c) =>
      ∏ v, K v (e p) (e p v)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hsplit (a : Fin c) :
        (∑ χ : Fin n → Fin c, ∏ v, K v (Fin.cons a χ) (Fin.cons (α := fun _ => Fin c) a χ v)) =
          K 0 (fun _ => ⟨0, hc⟩) a := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hfirst (χ : Fin n → Fin c) :
          K 0 (Fin.cons a χ) a = K 0 (fun _ => ⟨0, hc⟩) a :=
        hK 0 _ _ (fun _ hw => (Fin.not_lt_zero _ hw).elim) _
      simp only [hfirst, ← Finset.mul_sum]
      have htail : (∑ χ : Fin n → Fin c, ∏ v : Fin n, K v.succ (Fin.cons a χ) (χ v)) = 1 := by
        apply ih (fun v χ b => K v.succ (Fin.cons a χ) b)
        · intro v χ ψ hχ b
          apply hK v.succ _ _ _ b
          intro j hj
          refine Fin.cases ?_ (fun w => ?_) j hj
          · intro _
            simp
          · intro hw
            simpa only [Fin.cons_succ] using hχ w (Fin.succ_lt_succ_iff.mp hw)
        · exact fun v χ => hprob v.succ (Fin.cons a χ)
      rw [htail, mul_one]
    change (∑ a : Fin c, ∑ χ : Fin n → Fin c,
      ∏ v, K v (Fin.cons a χ) (Fin.cons (α := fun _ => Fin c) a χ v)) = 1
    simpa only [hsplit] using hprob 0 (fun _ => ⟨0, hc⟩)

/-- Passing each conditional color kernel to its uniform limit gives the
uniform coloring measure on the full product. -/
private theorem colorKernel_product_tendsto {n c : ℕ}
    (K : ℕ → Fin n → (Fin n → Fin c) → Fin c → ℝ)
    (hK : ∀ v χ a, Tendsto (fun k => K k v χ a) atTop (𝓝 (1 / (c : ℝ))))
    (f : (Fin n → Fin c) → ℝ) :
    Tendsto (fun k => ∑ χ, (∏ v, K k v χ (χ v)) * f χ) atTop (𝓝 (colorAverage f)) := by
  have hprod (χ : Fin n → Fin c) :
      Tendsto (fun k => ∏ v, K k v χ (χ v)) atTop (𝓝 ((1 / (c : ℝ)) ^ n)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (tendsto_finset_prod Finset.univ fun v _ => hK v χ (χ v))
  have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin n → Fin c)) fun χ _ =>
    (hprod χ).mul (tendsto_const_nhds (x := f χ))
  have heq : (∑ χ, (1 / (c : ℝ)) ^ n * f χ) = colorAverage f := by
    rw [← Finset.mul_sum, colorAverage, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [heq] at hsum
  exact hsum

private theorem fairPathAverage_sub {k : ℕ} (f g : (Fin k → Bool) → ℝ) :
    fairPathAverage (fun ω => f ω - g ω) = fairPathAverage f - fairPathAverage g := by
  simp only [fairPathAverage, Finset.sum_sub_distrib, sub_div]

private theorem cappedWalkTime_le_cap (N k i : ℕ) (ω : Fin k → Bool) :
    cappedWalkTime N 1 k i ω ≤ k := by
  induction k generalizing i with
  | zero => simp [cappedWalkTime]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkTime] <;> positivity
    | succ i =>
      by_cases hh : i + 1 < N
      · simp only [cappedWalkTime, if_pos hh, one_pow, Nat.cast_succ]
        linarith [ih (if ω 0 then i + 2 else i) (Fin.tail ω)]
      · simp [cappedWalkTime, hh] <;> positivity

private theorem cappedWalkPosition_sq_sub_time_mean (N k i : ℕ) (hi : i ≤ N) :
    fairPathAverage (fun ω => (cappedWalkPosition N k i ω : ℝ) ^ 2 -
      cappedWalkTime N 1 k i ω) = (i : ℝ) ^ 2 := by
  induction k generalizing i with
  | zero => simp [cappedWalkPosition, cappedWalkTime, fairPathAverage_const]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkPosition, cappedWalkTime, fairPathAverage_const]
    | succ i =>
      by_cases hh : i + 1 < N
      · rw [fairPathAverage_cons]
        simp only [cappedWalkPosition, cappedWalkTime, if_pos hh, Fin.cons_zero,
          Fin.tail_cons, Bool.false_eq_true, if_false, if_true, one_pow]
        have step (j : ℕ) (hj : j ≤ N) :
            fairPathAverage (fun ω => (cappedWalkPosition N k j ω : ℝ) ^ 2 -
              (1 + cappedWalkTime N 1 k j ω)) = (j : ℝ) ^ 2 - 1 := by
          have he (ω : Fin k → Bool) : (cappedWalkPosition N k j ω : ℝ) ^ 2 -
              (1 + cappedWalkTime N 1 k j ω) =
              ((cappedWalkPosition N k j ω : ℝ) ^ 2 - cappedWalkTime N 1 k j ω) - 1 := by ring
          simp only [he, fairPathAverage_sub _ (fun _ => 1), fairPathAverage_const, ih j hj]
        rw [step i (by omega), step (i + 2) (by omega)]
        push_cast
        ring
      · simp [cappedWalkPosition, cappedWalkTime, hh, fairPathAverage_const]

/-- The expected squared displacement at the capped exit equals the
expected number of steps taken. -/
private theorem cappedWalkPosition_displacement_sq (N k i : ℕ) (hi : i ≤ N) :
    fairPathAverage (fun ω => ((cappedWalkPosition N k i ω : ℝ) - i) ^ 2) =
      fairPathAverage (cappedWalkTime N 1 k i) := by
  have h := cappedWalkPosition_sq_sub_time_mean N k i hi
  rw [fairPathAverage_sub] at h
  have he (ω : Fin k → Bool) :
      ((cappedWalkPosition N k i ω : ℝ) - i) ^ 2 =
      ((cappedWalkPosition N k i ω : ℝ) ^ 2 -
        (2 * (i : ℝ)) * (cappedWalkPosition N k i ω : ℝ)) + (i : ℝ) ^ 2 := by ring
  simp only [he, fairPathAverage_add, fairPathAverage_mul, fairPathAverage_sub,
    fairPathAverage_const, cappedWalkPosition_mean N k i hi]
  nlinarith

/-- The probability of reaching either barrier at distance `a` from the
starting point in at most `k` fair steps is at most `k / a ^ 2`. -/
private theorem cappedWalk_boundary_probability_le (k a : ℕ) (ha : 0 < a) :
    fairPathAverage (fun ω =>
      if cappedWalkPosition (2 * a) k a ω = 0 ∨ cappedWalkPosition (2 * a) k a ω = 2 * a
        then (1 : ℝ) else 0) ≤ (k : ℝ) / (a : ℝ) ^ 2 := by
  let f (ω : Fin k → Bool) : ℝ :=
    if cappedWalkPosition (2 * a) k a ω = 0 ∨ cappedWalkPosition (2 * a) k a ω = 2 * a
      then 1 else 0
  have hp (ω : Fin k → Bool) :
      (a : ℝ) ^ 2 * f ω ≤ ((cappedWalkPosition (2 * a) k a ω : ℝ) - a) ^ 2 := by
    by_cases he : cappedWalkPosition (2 * a) k a ω = 0 ∨
        cappedWalkPosition (2 * a) k a ω = 2 * a
    · rw [show f ω = 1 from if_pos he, mul_one]
      rcases he with he | he <;> rw [he] <;> push_cast <;> nlinarith
    · rw [show f ω = 0 from if_neg he, mul_zero]
      exact sq_nonneg _
  have h := fairPathAverage_mono hp
  rw [fairPathAverage_mul, cappedWalkPosition_displacement_sq (2 * a) k a (by omega)] at h
  have hk := fairPathAverage_mono (fun ω => cappedWalkTime_le_cap (2 * a) k a ω)
  rw [fairPathAverage_const] at hk
  apply (le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast ha : (0 : ℝ) < a))).mpr
  rw [mul_comm]
  exact h.trans hk

/-- Maximum absolute position along an uncapped fair-step path, including
the initial position. -/
private def fairWalkRadius : (k : ℕ) → ℤ → (Fin k → Bool) → ℕ
  | 0, x, _ => x.natAbs
  | k + 1, x, ω => max x.natAbs
      (fairWalkRadius k (x + if ω 0 then 1 else -1) (Fin.tail ω))

private theorem fairWalkRadius_lt_iff_interior (a k i : ℕ) (hi : i ≤ 2 * a)
    (ω : Fin k → Bool) :
    fairWalkRadius k ((i : ℤ) - a) ω < a ↔
      0 < cappedWalkPosition (2 * a) k i ω ∧ cappedWalkPosition (2 * a) k i ω < 2 * a := by
  have hstart (j : ℕ) : ((j : ℤ) - a).natAbs < a ↔ 0 < j ∧ j < 2 * a := by omega
  induction k generalizing i with
  | zero => exact hstart i
  | succ k ih =>
    cases i with
    | zero =>
      simp only [fairWalkRadius, max_lt_iff, hstart, Nat.lt_irrefl, false_and,
        cappedWalkPosition]
    | succ i =>
      by_cases hh : i + 1 < 2 * a
      · simp only [fairWalkRadius, max_lt_iff, hstart, cappedWalkPosition, if_pos hh]
        have hx : 0 < i + 1 ∧ i + 1 < 2 * a := ⟨by omega, hh⟩
        rw [and_iff_right hx]
        have hj : (if ω 0 then i + 2 else i) ≤ 2 * a := by split <;> omega
        have hnext : (((i + 1 : ℕ) : ℤ) - a) + (if ω 0 then 1 else -1) =
            (((if ω 0 then i + 2 else i : ℕ) : ℤ) - a) := by split <;> push_cast <;> ring
        rw [hnext]
        exact ih _ hj _
      · simp only [fairWalkRadius, max_lt_iff, hstart, cappedWalkPosition, if_neg hh]
        exact ⟨fun h => (hh h.1.2).elim, fun h => (hh h.2).elim⟩

private theorem fairWalkRadius_tail_le (k a : ℕ) (ha : 0 < a) :
    fairPathAverage (fun ω => if a ≤ fairWalkRadius k 0 ω then (1 : ℝ) else 0) ≤
      (k : ℝ) / (a : ℝ) ^ 2 := by
  have he (ω : Fin k → Bool) :
      a ≤ fairWalkRadius k 0 ω ↔
        cappedWalkPosition (2 * a) k a ω = 0 ∨ cappedWalkPosition (2 * a) k a ω = 2 * a := by
    have h := fairWalkRadius_lt_iff_interior a k a (by omega) ω
    rw [sub_self] at h
    have hb := cappedWalkPosition_le (2 * a) k a (by omega) ω
    omega
  simpa only [he] using cappedWalk_boundary_probability_le k a ha

private theorem fairWalkRadius_le (k : ℕ) (x : ℤ) (ω : Fin k → Bool) :
    fairWalkRadius k x ω ≤ x.natAbs + k := by
  induction k generalizing x with
  | zero => simp [fairWalkRadius]
  | succ k ih =>
    have hstep : (x + if ω 0 then 1 else -1).natAbs ≤ x.natAbs + 1 := by
      apply (Int.natAbs_add_le _ _).trans
      split <;> simp
    rw [fairWalkRadius, max_le_iff]
    constructor
    · omega
    · have H := ih (x + if ω 0 then 1 else -1) (Fin.tail ω)
      omega

private theorem fairPathAverage_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin k → Bool) → ℝ) :
    fairPathAverage (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, fairPathAverage (f i) := by
  unfold fairPathAverage
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem sum_range_tail_indicator (r L : ℕ) (hr : r ≤ L) :
    (∑ t ∈ Finset.range L, if t < r then (1 : ℝ) else 0) = r := by
  classical
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range L).filter (fun t => t < r) = Finset.range r := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hfilter]

/-- The expected maximum displacement is at most `m + k/m`; taking
`m` near the square root of `k` gives the short-window estimate. -/
private theorem fairWalkRadius_mean_le (k m : ℕ) (hm : 0 < m) :
    fairPathAverage (fun ω => (fairWalkRadius k 0 ω : ℝ)) ≤ (m : ℝ) + (k : ℝ) / m := by
  let B (j : ℕ) (ω : Fin k → Bool) : ℝ := if m + j + 1 ≤ fairWalkRadius k 0 ω then 1 else 0
  have hpoint (ω : Fin k → Bool) : (fairWalkRadius k 0 ω : ℝ) ≤
      (m : ℝ) + ∑ j ∈ Finset.range k, B j ω := by
    let r := fairWalkRadius k 0 ω
    have hr : r ≤ k := by simpa [r] using fairWalkRadius_le k 0 ω
    have hle : r - m ≤ k := by omega
    have he (j : ℕ) : B j ω = if j < r - m then 1 else 0 := by
      have hiff : m + j + 1 ≤ fairWalkRadius k 0 ω ↔ j < r - m := by
        change m + j + 1 ≤ r ↔ _
        omega
      simp only [B, hiff]
    rw [show (∑ j ∈ Finset.range k, B j ω) = ((r - m : ℕ) : ℝ) by
      simp only [he, sum_range_tail_indicator (r - m) k hle]]
    exact_mod_cast (show r ≤ m + (r - m) by omega)
  have H := fairPathAverage_mono hpoint
  rw [fairPathAverage_add, fairPathAverage_const, fairPathAverage_sum] at H
  have htail (j : ℕ) : fairPathAverage (B j) ≤ (k : ℝ) *
      (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) := by
    have h1 : 0 < ((m + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + j by omega)
    have h2 : 0 < ((m + j + 1 : ℕ) : ℝ) := by positivity
    apply (fairWalkRadius_tail_le k (m + j + 1) (by omega)).trans
    have hdiff : (1 : ℝ) / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ) =
        1 / (((m + j : ℕ) : ℝ) * ((m + j + 1 : ℕ) : ℝ)) := by
      push_cast at h1 h2 ⊢
      field_simp [h1.ne', h2.ne']
    rw [hdiff, mul_one_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos h1 h2)
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ h2.le
    exact_mod_cast (show m + j ≤ m + j + 1 by omega)
  have htel (L : ℕ) :
      (∑ j ∈ Finset.range L, ((k : ℝ) *
        (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)))) =
        (k : ℝ) * (1 / (m : ℝ) - 1 / ((m + L : ℕ) : ℝ)) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  apply H.trans
  apply add_le_add_left
  calc
    _ ≤ ∑ j ∈ Finset.range k, (k : ℝ) *
        (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun j _ => htail j
    _ = _ := htel k
    _ ≤ _ := by
      rw [← mul_one_div (k : ℝ) (m : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (show 0 ≤ (1 : ℝ) / ((m + k : ℕ) : ℝ) by positivity)) (Nat.cast_nonneg _)

/-- Number of upward steps in a fair path. The lattice endpoint is twice
this count minus the path length. -/
private def fairWalkUpCount : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, ω => fairWalkUpCount k (Fin.tail ω) + if ω 0 then 1 else 0

private theorem fairWalkUpCount_mass (k j : ℕ) :
    fairPathAverage (fun ω => if fairWalkUpCount k ω = j then (1 : ℝ) else 0) =
      (k.choose j : ℝ) / (2 : ℝ) ^ k := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [fairWalkUpCount, fairPathAverage_const]
  | succ k ih =>
    rw [fairPathAverage_cons]
    cases j with
    | zero =>
      simp only [fairWalkUpCount, Fin.tail_cons, Fin.cons_zero, Bool.false_eq_true, if_false,
        if_true, Nat.add_zero, Nat.add_one_ne_zero, fairPathAverage_const, ih, Nat.choose_zero_right]
      rw [pow_succ]
      ring
    | succ j =>
      simp only [fairWalkUpCount, Fin.tail_cons, Fin.cons_zero, Bool.false_eq_true, if_false,
        if_true, Nat.add_zero, Nat.add_right_cancel_iff, ih, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

private theorem centralBinom_mass_bound (n : ℕ) :
    (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  let p (n : ℕ) := (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n
  have hp (n : ℕ) : 0 ≤ p n := by positivity
  have hstep (n : ℕ) : p (n + 1) = ((2 * (n : ℝ) + 1) / (2 * (n + 1))) * p n := by
    have H := Nat.succ_mul_centralBinom_succ n
    have H' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by exact_mod_cast H
    have hpow : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hs : (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [p, pow_succ]
    field_simp [hpow, hs]
    nlinarith [congrArg (fun x : ℝ => (2 * (4 : ℝ) ^ n) * x) H']
  have hsq (n : ℕ) : p n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
    induction n with
    | zero => norm_num [p]
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hratio :
          ((2 * (n : ℝ) + 1) / (2 * (n + 1))) ^ 2 * ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
        rw [div_pow, div_mul_eq_mul_div]
        apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
        nlinarith
      rw [hstep, mul_pow, Nat.cast_succ]
      calc
        _ = (((2 * (n : ℝ) + 1) / (2 * (n + 1))) ^ 2 * ((n : ℝ) + 2)) * p n ^ 2 := by ring
        _ ≤ ((n : ℝ) + 1) * p n ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
        _ ≤ 1 := by linarith
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  apply (le_div_iff₀ hs).mpr
  have H : (p n * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq n
  nlinarith [mul_nonneg (hp n) hs.le]

/-- A uniform atom bound for the count of upward steps, of order
`1 / sqrt k` for a fair walk of length `k`. -/
private theorem fairWalkUpCount_mass_le (k j : ℕ) :
    fairPathAverage (fun ω => if fairWalkUpCount k ω = j then (1 : ℝ) else 0) ≤
      1 / Real.sqrt (((k / 2 : ℕ) : ℝ) + 1) := by
  let n := k / 2
  have hne : k = 2 * n ∨ k = 2 * n + 1 := by dsimp [n]; omega
  rw [fairWalkUpCount_mass]
  change (k.choose j : ℝ) / (2 : ℝ) ^ k ≤ 1 / Real.sqrt ((n : ℝ) + 1)
  have evenBound (a : ℕ) :
      ((2 * n).choose a : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    have hp : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    rw [hp]
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_centralBinom a n) (by positivity)).trans
      (centralBinom_mass_bound n)
  rcases hne with hk | hk
  · rw [hk]
    exact evenBound j
  · rw [hk]
    cases j with
    | zero =>
      have h := evenBound 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at h ⊢
      rw [pow_succ]
      have hp : 0 < (2 : ℝ) ^ (2 * n) := by positivity
      exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hp
        (show (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n) * 2 by linarith)).trans h
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      linarith [evenBound j, evenBound (j + 1),
        show (((2 * n).choose j : ℝ) + ((2 * n).choose (j + 1) : ℝ)) /
            ((2 : ℝ) ^ (2 * n) * 2) =
          ((((2 * n).choose j : ℝ) / (2 : ℝ) ^ (2 * n)) +
            (((2 * n).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * n))) / 2 by
              rw [← add_div, div_div]]

private def fairWalkDisplacement {k : ℕ} (ω : Fin k → Bool) : ℤ :=
  2 * (fairWalkUpCount k ω : ℤ) - k

private theorem fairWalkDisplacement_mass_le (k : ℕ) (x : ℤ) :
    fairPathAverage (fun ω : Fin k → Bool =>
      if fairWalkDisplacement ω = x then (1 : ℝ) else 0) ≤
      1 / Real.sqrt (((k / 2 : ℕ) : ℝ) + 1) := by
  by_cases hx : ∃ j : ℕ, 2 * (j : ℤ) - (k : ℤ) = x
  · obtain ⟨j, hj⟩ := hx
    have he (ω : Fin k → Bool) : fairWalkDisplacement ω = x ↔ fairWalkUpCount k ω = j := by
      unfold fairWalkDisplacement
      omega
    simpa only [he] using fairWalkUpCount_mass_le k j
  · have he (ω : Fin k → Bool) : ¬ fairWalkDisplacement ω = x :=
      fun hh => hx ⟨fairWalkUpCount k ω, hh⟩
    simp only [if_neg (he _), fairPathAverage_const]
    positivity

/-- A deterministic cut splits a uniform fair path into independent
uniform paths. -/
private theorem fairPathAverage_append {n k : ℕ} (f : (Fin (n + k) → Bool) → ℝ) :
    fairPathAverage f = fairPathAverage (fun q : Fin k → Bool =>
      fairPathAverage (fun p : Fin n → Bool => f (Fin.append p q))) := by
  classical
  let e : ((Fin k → Bool) × (Fin n → Bool)) ≃ (Fin (n + k) → Bool) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv n k)
  unfold fairPathAverage
  rw [← Fintype.sum_equiv e (fun a => f (Fin.append a.2 a.1)) f (fun _ => rfl),
    Fintype.sum_prod_type, pow_add]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv, mul_assoc]

/-- The mass of a real interval of integer radius for the lattice endpoint
is bounded by its number of possible integer points times the atom bound. -/
private theorem fairWalkDisplacement_interval_le (n r : ℕ) (x : ℝ) :
    fairPathAverage (fun p : Fin n → Bool =>
      if |(fairWalkDisplacement p : ℝ) - x| ≤ r then (1 : ℝ) else 0) ≤
      (2 * (r : ℝ) + 1) / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) := by
  classical
  let S := Finset.Icc (⌈x⌉ - (r : ℤ)) (⌈x⌉ + (r : ℤ))
  have hS (p : Fin n → Bool) (hp : |(fairWalkDisplacement p : ℝ) - x| ≤ r) :
      fairWalkDisplacement p ∈ S := by
    obtain ⟨hl, hu⟩ := abs_le.mp hp
    have h₁ : x ≤ ((fairWalkDisplacement p + (r : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    have h₂ : ((fairWalkDisplacement p : ℝ)) ≤ (⌈x⌉ : ℝ) + (r : ℝ) := by
      linarith [Int.le_ceil x]
    have h₁' := Int.ceil_le.mpr h₁
    have h₂' : fairWalkDisplacement p ≤ ⌈x⌉ + (r : ℤ) := by exact_mod_cast h₂
    exact Finset.mem_Icc.mpr ⟨by omega, h₂'⟩
  have hpoint (p : Fin n → Bool) :
      (if |(fairWalkDisplacement p : ℝ) - x| ≤ r then (1 : ℝ) else 0) ≤
        ∑ j ∈ S, if fairWalkDisplacement p = j then (1 : ℝ) else 0 := by
    split
    · next hh =>
        simpa using (Finset.single_le_sum (f := fun j => if fairWalkDisplacement p = j
          then (1 : ℝ) else 0) (fun _ _ => by dsimp only; split <;> norm_num) (hS p hh))
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have hcard : (S.card : ℝ) = 2 * (r : ℝ) + 1 := by
    have hnat : S.card = 2 * r + 1 := by
      dsimp only [S]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hnat
  apply (fairPathAverage_mono hpoint).trans
  rw [fairPathAverage_sum, ← hcard]
  calc
    _ ≤ ∑ j ∈ S, 1 / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) :=
      Finset.sum_le_sum fun j _ => fairWalkDisplacement_mass_le n j
    _ = _ := by simp [div_eq_mul_inv]

/-- For independent initial and window paths, the probability that the
initial endpoint is within the window's radius of a threshold. -/
private theorem fairWalk_window_threshold_le (n k m : ℕ) (hm : 0 < m) (x : ℝ) :
    fairPathAverage (fun q : Fin k → Bool =>
      fairPathAverage (fun p : Fin n → Bool =>
        if |(fairWalkDisplacement p : ℝ) - x| ≤ fairWalkRadius k 0 q then (1 : ℝ) else 0)) ≤
      (2 * ((m : ℝ) + (k : ℝ) / m) + 1) / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) := by
  let d := Real.sqrt (((n / 2 : ℕ) : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have h := fairPathAverage_mono (fun q : Fin k → Bool =>
    fairWalkDisplacement_interval_le n (fairWalkRadius k 0 q) x)
  change _ ≤ fairPathAverage (fun q : Fin k → Bool => (2 * (fairWalkRadius k 0 q : ℝ) + 1) / d) at h
  apply h.trans
  change _ ≤ (2 * ((m : ℝ) + (k : ℝ) / m) + 1) / d
  simp only [div_eq_mul_inv, add_mul]
  have he (q : Fin k → Bool) :
      2 * (fairWalkRadius k 0 q : ℝ) * d⁻¹ = (2 * d⁻¹) * fairWalkRadius k 0 q := by ring
  simp only [he, one_mul, fairPathAverage_add, fairPathAverage_mul, fairPathAverage_const]
  have hbound := mul_le_mul_of_nonneg_left (fairWalkRadius_mean_le k m hm)
    (show 0 ≤ 2 * d⁻¹ by positivity)
  simp only [div_eq_mul_inv] at hbound
  nlinarith only [hbound]

/-- The Taylor polynomial cancels when replacing one fair step by a
random step with the same first two moments. -/
private theorem fair_step_replacement_error (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (x h A B C : ℝ)
    (h₁ : Integrable (fun y : ℝ => y) ν)
    (h₂ : Integrable (fun y : ℝ => y ^ 2) ν)
    (h₃ : Integrable (fun y : ℝ => |y| ^ 3) ν)
    (hf : Integrable (fun y => f (x + h * y)) ν)
    (hmean : (∫ y : ℝ, y ∂ν) = 0)
    (hvar : (∫ y : ℝ, y ^ 2 ∂ν) = 1)
    (htaylor : ∀ t : ℝ, |f (x + t) - (f x + A * t + B * t ^ 2)| ≤ C * |t| ^ 3) :
    |(f (x + h) + f (x - h)) / 2 - ∫ y, f (x + h * y) ∂ν| ≤
      C * |h| ^ 3 * (1 + ∫ y : ℝ, |y| ^ 3 ∂ν) := by
  let P := f x + B * h ^ 2
  let R (y : ℝ) := f (x + h * y) - (f x + (A * h) * y + (B * h ^ 2) * y ^ 2)
  have hpoly : Integrable (fun y : ℝ => f x + (A * h) * y + (B * h ^ 2) * y ^ 2) ν :=
    ((integrable_const _).add (h₁.const_mul _)).add (h₂.const_mul _)
  have hR (y : ℝ) : |R y| ≤ (C * |h| ^ 3) * |y| ^ 3 := by
    have he : R y = f (x + h * y) - (f x + A * (h * y) + B * (h * y) ^ 2) := by
      dsimp only [R]
      ring_nf
    rw [he]
    simpa only [abs_mul, mul_pow, mul_assoc] using htaylor (h * y)
  have hnorm : |∫ y, R y ∂ν| ≤ (C * |h| ^ 3) * ∫ y : ℝ, |y| ^ 3 ∂ν := by
    rw [← integral_const_mul]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le (f := R) (h₃.const_mul (C * |h| ^ 3))
        (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hR y)
  have hpolyInt : (∫ y : ℝ, f x + (A * h) * y + (B * h ^ 2) * y ^ 2 ∂ν) = P := by
    calc
      _ = (∫ y : ℝ, f x + (A * h) * y ∂ν) + ∫ y : ℝ, (B * h ^ 2) * y ^ 2 ∂ν :=
        integral_add ((integrable_const _).add (h₁.const_mul _)) (h₂.const_mul _)
      _ = ((∫ _ : ℝ, f x ∂ν) + ∫ y : ℝ, (A * h) * y ∂ν) +
          ∫ y : ℝ, (B * h ^ 2) * y ^ 2 ∂ν :=
        congrArg (· + _) (integral_add (integrable_const _) (h₁.const_mul _))
      _ = P := by
        rw [integral_const_mul (A * h) (fun y : ℝ => y), hmean]
        simp [integral_const_mul, hvar, P]
  have hInt : (∫ y, R y ∂ν) = (∫ y, f (x + h * y) ∂ν) - P := by
    exact (integral_sub hf hpoly).trans (congrArg ((∫ y, f (x + h * y) ∂ν) - ·) hpolyInt)
  have hfair : |(f (x + h) + f (x - h)) / 2 - P| ≤ C * |h| ^ 3 := by
    have hplus := abs_le.mp (htaylor h)
    have hminus := abs_le.mp (htaylor (-h))
    simp only [abs_neg, neg_sq, ← sub_eq_add_neg] at hminus
    exact abs_le.mpr ⟨by dsimp [P]; linarith [hplus.1, hminus.1],
      by dsimp [P]; linarith [hplus.2, hminus.2]⟩
  rw [hInt] at hnorm
  have he : (f (x + h) + f (x - h)) / 2 - ∫ y, f (x + h * y) ∂ν =
      ((f (x + h) + f (x - h)) / 2 - P) - ((∫ y, f (x + h * y) ∂ν) - P) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add hfair hnorm).trans_eq (by ring))

/-- A bounded cubic Taylor remainder gives a uniform error estimate for
replacing a symmetric step with a scaled standard Gaussian. -/
private theorem fair_step_standardNormal_error (f : ℝ → ℝ) (x h A B C : ℝ)
    (hf : Integrable (fun y => f (x + h * y)) standardNormalMeasure)
    (htaylor : ∀ t : ℝ, |f (x + t) - (f x + A * t + B * t ^ 2)| ≤ C * |t| ^ 3) :
    |(f (x + h) + f (x - h)) / 2 - ∫ y, f (x + h * y) ∂standardNormalMeasure| ≤
      5 * C * |h| ^ 3 := by
  letI := standardNormalMeasure_probability
  obtain ⟨h₁, h₂, h₃, hmean, hvar⟩ := standardNormalMeasure_moments
  have h₄ : Integrable (fun y : ℝ => y ^ 4) standardNormalMeasure :=
    standardNormalMeasure_integrable _ (normalDensity_pow_integrable 4)
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) standardNormalMeasure := integrable_const _
  have hadd : Integrable (fun y : ℝ => 1 + y ^ 4) standardNormalMeasure := hconst.add h₄
  have hfour : (∫ y : ℝ, y ^ 4 ∂standardNormalMeasure) = 3 := by
    rw [standardNormalMeasure_integral, normalDensity_fourthMoment]
  have hthird : (∫ y : ℝ, |y| ^ 3 ∂standardNormalMeasure) ≤ 4 := by
    have hpoint (y : ℝ) : |y| ^ 3 ≤ 1 + y ^ 4 := by
      by_cases hy : |y| ≤ 1
      · have H := pow_le_pow_left₀ (abs_nonneg y) hy 3
        nlinarith [pow_nonneg (abs_nonneg y) 4, pow_nonneg (sq_nonneg y) 2]
      · have H := mul_le_mul_of_nonneg_right (le_of_not_ge hy) (pow_nonneg (abs_nonneg y) 3)
        have he : |y| * |y| ^ 3 = y ^ 4 := by
          rw [← pow_succ', show (3 : ℕ) + 1 = 4 by decide, ← abs_pow,
            abs_of_nonneg (by positivity : 0 ≤ y ^ 4)]
        linarith
    calc
      _ ≤ ∫ y : ℝ, 1 + y ^ 4 ∂standardNormalMeasure :=
        integral_mono (f := fun y : ℝ => |y| ^ 3) (g := fun y : ℝ => 1 + y ^ 4)
          h₃ hadd hpoint
      _ = ((∫ _ : ℝ, (1 : ℝ) ∂standardNormalMeasure) +
          ∫ y : ℝ, y ^ 4 ∂standardNormalMeasure) :=
        integral_add hconst h₄
      _ = 4 := by norm_num [hfour]
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using htaylor 1)
  apply (fair_step_replacement_error standardNormalMeasure f x h A B C h₁ h₂ h₃ hf
    hmean hvar htaylor).trans
  calc
    _ ≤ (C * |h| ^ 3) * (1 + 4) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hthird 1) (by positivity)
    _ = _ := by ring

/-- The one-step replacement errors telescope along the walk. -/
private theorem fairWalk_test_error (g : ℕ → ℝ → ℝ) (h ε : ℝ)
    (hstep : ∀ k x, |(g k (x + h) + g k (x - h)) / 2 - g (k + 1) x| ≤ ε)
    (k : ℕ) (x : ℝ) :
    |fairPathAverage (fun ω : Fin k → Bool => g 0 (x + h * (fairWalkDisplacement ω : ℝ))) - g k x| ≤
      (k : ℝ) * ε := by
  induction k generalizing x with
  | zero => simp [fairWalkDisplacement, fairWalkUpCount, fairPathAverage_const]
  | succ k ih =>
    have hfalse (ω : Fin k → Bool) :
        x + h * (fairWalkDisplacement (Fin.cons false ω) : ℝ) =
          (x - h) + h * (fairWalkDisplacement ω : ℝ) := by
      simp only [fairWalkDisplacement, fairWalkUpCount, Fin.tail_cons, Fin.cons_zero,
        Bool.false_eq_true, if_false, Nat.add_zero]
      push_cast
      ring
    have htrue (ω : Fin k → Bool) :
        x + h * (fairWalkDisplacement (Fin.cons true ω) : ℝ) =
          (x + h) + h * (fairWalkDisplacement ω : ℝ) := by
      simp only [fairWalkDisplacement, fairWalkUpCount, Fin.tail_cons, Fin.cons_zero, if_true]
      push_cast
      ring
    rw [fairPathAverage_cons]
    simp only [hfalse, htrue]
    have h₁ := abs_le.mp (ih (x + h))
    have h₂ := abs_le.mp (ih (x - h))
    have h₃ := abs_le.mp (hstep k x)
    rw [Nat.cast_succ]
    exact abs_le.mpr ⟨by nlinarith [h₁.1, h₂.1, h₃.1], by nlinarith [h₁.2, h₂.2, h₃.2]⟩

private theorem normalCDF_hasDerivAt (x : ℝ) : HasDerivAt normalCDF (normalDensity x) x := by
  have hcont : Continuous normalDensity := by unfold normalDensity; fun_prop
  have he (y : ℝ) : normalCDF y = normalCDF 0 + ∫ t in (0 : ℝ)..y, normalDensity t := by
    rcases le_total 0 y with hy | hy
    · rw [intervalIntegral.integral_of_le hy, ← normalCDF_sub_eq_interval hy]
      ring
    · rw [intervalIntegral.integral_of_ge hy, ← normalCDF_sub_eq_interval hy]
      ring
  have H := intervalIntegral.integral_hasDerivAt_right
    (normalDensity_integrable.intervalIntegrable : IntervalIntegrable normalDensity volume 0 x)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [funext he]
  exact H.const_add (normalCDF 0)

private theorem normalDensity_hasDerivAt (x : ℝ) :
    HasDerivAt normalDensity (-x * normalDensity x) x := by
  unfold normalDensity
  have hd : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1 <;> simp <;> ring
  convert hd.exp.div_const (Real.sqrt (2 * Real.pi)) using 1
  ring

/-- Gaussian smoothing of the threshold test with variance `s`. -/
private def smoothedNormalCDF (a s x : ℝ) : ℝ :=
  normalCDF ((a - x) / Real.sqrt s)

private theorem smoothedNormalCDF_space_deriv (a s x : ℝ) :
    HasDerivAt (smoothedNormalCDF a s)
      (-(normalDensity ((a - x) / Real.sqrt s)) / Real.sqrt s) x := by
  let q := (a - x) / Real.sqrt s
  have hu : HasDerivAt (fun y : ℝ => (a - y) / Real.sqrt s) (-1 / Real.sqrt s) x :=
    ((hasDerivAt_id x).const_sub a).div_const _
  convert (normalCDF_hasDerivAt q).comp x hu using 1
  simp only [q, mul_div_assoc, mul_neg, mul_one, neg_div]
  ring

private theorem smoothedNormalCDF_second_space_deriv (a s x : ℝ) :
    HasDerivAt (deriv (smoothedNormalCDF a s))
      (-((a - x) / Real.sqrt s) * normalDensity ((a - x) / Real.sqrt s) / (Real.sqrt s) ^ 2) x := by
  let q := (a - x) / Real.sqrt s
  have he : deriv (smoothedNormalCDF a s) =
      fun y => -(normalDensity ((a - y) / Real.sqrt s)) / Real.sqrt s :=
    funext fun y => (smoothedNormalCDF_space_deriv a s y).deriv
  rw [he]
  have hu : HasDerivAt (fun y : ℝ => (a - y) / Real.sqrt s) (-1 / Real.sqrt s) x :=
    ((hasDerivAt_id x).const_sub a).div_const _
  convert (((normalDensity_hasDerivAt q).comp x hu).neg.div_const (Real.sqrt s)) using 1
  dsimp only [q]
  ring

private theorem smoothedNormalCDF_time_deriv (a x s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => smoothedNormalCDF a t x)
      (-((a - x) / Real.sqrt s) * normalDensity ((a - x) / Real.sqrt s) / (2 * s)) s := by
  let q := (a - x) / Real.sqrt s
  have hs' : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hu := (hasDerivAt_const s (a - x)).div (Real.hasDerivAt_sqrt hs.ne') hs'
  convert (normalCDF_hasDerivAt q).comp s hu using 1
  dsimp only [q]
  rw [Real.sq_sqrt hs.le]
  field_simp [hs.ne', hs']
  <;> ring

/-- Gaussian smoothing solves the heat equation with diffusion coefficient
one half. -/
private theorem smoothedNormalCDF_heat (a x s : ℝ) (hs : 0 < s) :
    deriv (fun t => smoothedNormalCDF a t x) s =
      deriv (deriv (smoothedNormalCDF a s)) x / 2 := by
  rw [(smoothedNormalCDF_time_deriv a x s hs).deriv,
    (smoothedNormalCDF_second_space_deriv a s x).deriv, Real.sq_sqrt hs.le]
  ring

private theorem smoothedNormalCDF_third_space_deriv (a s x : ℝ) :
    HasDerivAt (deriv (deriv (smoothedNormalCDF a s)))
      ((1 - ((a - x) / Real.sqrt s) ^ 2) * normalDensity ((a - x) / Real.sqrt s) /
        (Real.sqrt s) ^ 3) x := by
  let q := (a - x) / Real.sqrt s
  rw [show deriv (deriv (smoothedNormalCDF a s)) =
      (fun y => -((a - y) / Real.sqrt s) * normalDensity ((a - y) / Real.sqrt s) /
        (Real.sqrt s) ^ 2) from funext fun y => (smoothedNormalCDF_second_space_deriv a s y).deriv]
  have hu : HasDerivAt (fun y : ℝ => (a - y) / Real.sqrt s) (-1 / Real.sqrt s) x :=
    ((hasDerivAt_id x).const_sub a).div_const _
  convert ((hu.neg.mul ((normalDensity_hasDerivAt q).comp x hu)).div_const
    ((Real.sqrt s) ^ 2)) using 1
  simp only [q, Function.comp_apply]
  ring

private theorem smoothedNormalCDF_time_deriv_formula_hasDerivAt (a x s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => -((a - x) / Real.sqrt t) * normalDensity ((a - x) / Real.sqrt t) /
      (2 * t))
      (((a - x) / Real.sqrt s) * (3 - ((a - x) / Real.sqrt s) ^ 2) *
        normalDensity ((a - x) / Real.sqrt s) / (4 * s ^ 2)) s := by
  let q := (a - x) / Real.sqrt s
  have hs' : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hu : HasDerivAt (fun t => (a - x) / Real.sqrt t) (-q / (2 * s)) s := by
    convert (hasDerivAt_const s (a - x)).div (Real.hasDerivAt_sqrt hs.ne') hs' using 1
    dsimp only [q]
    rw [Real.sq_sqrt hs.le]
    field_simp [hs.ne', hs'] <;> ring <;> simp
  have hd := ((hu.neg.mul ((normalDensity_hasDerivAt q).comp s hu))).div
    ((hasDerivAt_id s).const_mul (2 : ℝ)) (by positivity : 2 * s ≠ 0)
  convert hd using 1
  simp only [Function.comp_apply, id_eq, show (a - x) / Real.sqrt s = q from rfl]
  field_simp [hs.ne']
  <;> ring

private theorem mul_exp_neg_le_one (u : ℝ) :
    u * Real.exp (-u) ≤ 1 := by
  have he : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr he

private theorem gaussian_exponential_moment_bounds (z : ℝ) :
    let E := Real.exp (-(z ^ 2) / 2)
    E ≤ 1 ∧ z ^ 2 * E ≤ 2 ∧ z ^ 4 * E ≤ 16 := by
  dsimp only
  refine ⟨Real.exp_le_one_iff.mpr (by linarith [sq_nonneg z]), ?_, ?_⟩
  · have H := mul_exp_neg_le_one (z ^ 2 / 2)
    have he : -(z ^ 2 / 2) = -(z ^ 2) / 2 := by ring
    rw [he] at H
    linarith
  · let u := z ^ 2 / 4
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have H := pow_le_pow_left₀ (mul_nonneg hu (Real.exp_pos _).le) (mul_exp_neg_le_one u) 2
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, one_pow] at H
    have he : (2 : ℝ) * -u = -(z ^ 2) / 2 := by dsimp [u]; ring
    rw [he] at H
    have hp : u ^ 2 = z ^ 4 / 16 := by dsimp [u]; ring
    rw [hp] at H
    linarith

private theorem gaussian_odd_exponential_moment_bounds (z : ℝ) :
    let E := Real.exp (-(z ^ 2) / 2)
    |z| * E ≤ 17 ∧ |z| ^ 3 * E ≤ 17 := by
  let E := Real.exp (-(z ^ 2) / 2)
  obtain ⟨hE, _, h4⟩ := gaussian_exponential_moment_bounds z
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hpow (j : ℕ) (hj : j ≤ 4) : |z| ^ j ≤ 1 + z ^ 4 := by
    by_cases h : |z| ≤ 1
    · have H := pow_le_pow_left₀ (abs_nonneg z) h j
      simp only [one_pow] at H
      linarith [show 0 ≤ z ^ 4 by positivity]
    · have H := pow_le_pow_right₀ (le_of_not_ge h) hj
      have he : |z| ^ 4 = z ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (show 0 ≤ z ^ 4 by positivity)]
      rw [he] at H
      linarith
  have h (j : ℕ) (hj : j ≤ 4) : |z| ^ j * E ≤ 17 := by
    have H := mul_le_mul_of_nonneg_right (hpow j hj) hE₀
    change E ≤ 1 at hE
    change z ^ 4 * E ≤ 16 at h4
    linarith
  exact ⟨by simpa only [pow_one] using h 1 (by decide), h 3 (by decide)⟩

private theorem smoothedNormalCDF_third_space_deriv_bound (a x s : ℝ) (hs : 0 < s) :
    |deriv (deriv (deriv (smoothedNormalCDF a s))) x| ≤
      3 / (Real.sqrt (2 * Real.pi) * (Real.sqrt s) ^ 3) := by
  let z := (a - x) / Real.sqrt s
  let E := Real.exp (-(z ^ 2) / 2)
  let D := Real.sqrt (2 * Real.pi)
  have hD : 0 < D := by dsimp [D]; positivity
  have hs' : 0 < (Real.sqrt s) ^ 3 := by positivity
  obtain ⟨hE, h2, _⟩ := gaussian_exponential_moment_bounds z
  have hp : |1 - z ^ 2| * E ≤ 3 := by
    have H := mul_le_mul_of_nonneg_right (abs_sub (1 : ℝ) (z ^ 2)) (show 0 ≤ E by positivity)
    simp only [abs_one, abs_of_nonneg (sq_nonneg z)] at H
    change E ≤ 1 at hE
    change z ^ 2 * E ≤ 2 at h2
    linarith
  rw [(smoothedNormalCDF_third_space_deriv a s x).deriv]
  change |(1 - z ^ 2) * (E / D) / (Real.sqrt s) ^ 3| ≤ 3 / (D * (Real.sqrt s) ^ 3)
  simp only [abs_div, abs_mul, abs_of_nonneg hs'.le, abs_of_nonneg hD.le,
    abs_of_nonneg (show 0 ≤ E by positivity)]
  rw [← mul_div_assoc, div_div]
  exact div_le_div_of_nonneg_right hp (mul_nonneg hD.le hs'.le)

private theorem smoothedNormalCDF_time_second_bound (a x s : ℝ) (hs : 0 < s) :
    |deriv (fun t => -((a - x) / Real.sqrt t) * normalDensity ((a - x) / Real.sqrt t) /
      (2 * t)) s| ≤ 68 / (Real.sqrt (2 * Real.pi) * (4 * s ^ 2)) := by
  let z := (a - x) / Real.sqrt s
  let E := Real.exp (-(z ^ 2) / 2)
  let D := Real.sqrt (2 * Real.pi)
  have hD : 0 < D := by dsimp [D]; positivity
  have hs' : 0 < 4 * s ^ 2 := by positivity
  obtain ⟨h1, h3⟩ := gaussian_odd_exponential_moment_bounds z
  have hp : |z| * |3 - z ^ 2| * E ≤ 68 := by
    have H := mul_le_mul_of_nonneg_right (abs_sub (3 : ℝ) (z ^ 2))
      (show 0 ≤ |z| * E by positivity)
    simp only [abs_of_nonneg (sq_nonneg z), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at H
    have hsq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [hsq] at H ⊢
    change |z| * E ≤ 17 at h1
    change |z| ^ 3 * E ≤ 17 at h3
    nlinarith only [H, h1, h3]
  rw [(smoothedNormalCDF_time_deriv_formula_hasDerivAt a x s hs).deriv]
  change |z * (3 - z ^ 2) * (E / D) / (4 * s ^ 2)| ≤ 68 / (D * (4 * s ^ 2))
  have he : |z * (3 - z ^ 2) * (E / D) / (4 * s ^ 2)| =
      (|z| * |3 - z ^ 2| * E) / (D * (4 * s ^ 2)) := by
    simp only [abs_div, abs_mul, abs_of_nonneg hD.le,
      abs_of_nonneg (show 0 ≤ E by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sq_nonneg s)]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right hp (mul_nonneg hD.le hs'.le)

private theorem abs_sub_le_of_mem_unordered_interval {x y t : ℝ} (ht : t ∈ Set.uIcc x y) :
    |t - x| ≤ |y - x| := by
  rcases le_total x y with h | h
  · rw [Set.uIcc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right ht.2 _
  · rw [Set.uIcc_of_ge h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [ht.1]

private theorem linear_remainder_bound (f f₁ f₂ : ℝ → ℝ) (x y C : ℝ) (hC : 0 ≤ C)
    (h₁ : ∀ t ∈ Set.uIcc x y, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ Set.uIcc x y, HasDerivAt f₁ (f₂ t) t)
    (hbound : ∀ t ∈ Set.uIcc x y, |f₂ t| ≤ C) :
    |f y - f x - f₁ x * (y - x)| ≤ C * |y - x| ^ 2 := by
  let S := Set.uIcc x y
  have hx : x ∈ S := Set.left_mem_uIcc
  have hy : y ∈ S := Set.right_mem_uIcc
  have hLip (t : ℝ) (ht : t ∈ S) : |f₁ t - f₁ x| ≤ C * |t - x| := by
    simpa only [Real.norm_eq_abs] using (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (h₂ z hz).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hbound z hz) hx ht
  let R (t : ℝ) := f t - f x - f₁ x * (t - x)
  have hR (t : ℝ) (ht : t ∈ S) : HasDerivAt R (f₁ t - f₁ x) t := by
    convert ((h₁ t ht).sub_const (f x)).sub (((hasDerivAt_id t).sub_const x).const_mul (f₁ x))
      using 1 <;> simp [R]
  have H := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hR t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hLip t ht).trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_unordered_interval ht) hC))
    hx hy
  simpa [R, Real.norm_eq_abs, pow_two, mul_assoc] using H

private theorem quadratic_remainder_bound (f f₁ f₂ f₃ : ℝ → ℝ) (x y C : ℝ) (hC : 0 ≤ C)
    (h₁ : ∀ t ∈ Set.uIcc x y, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ Set.uIcc x y, HasDerivAt f₁ (f₂ t) t)
    (h₃ : ∀ t ∈ Set.uIcc x y, HasDerivAt f₂ (f₃ t) t)
    (hbound : ∀ t ∈ Set.uIcc x y, |f₃ t| ≤ C) :
    |f y - f x - f₁ x * (y - x) - f₂ x * (y - x) ^ 2 / 2| ≤ C * |y - x| ^ 3 := by
  let S := Set.uIcc x y
  have hx : x ∈ S := Set.left_mem_uIcc
  have hy : y ∈ S := Set.right_mem_uIcc
  let R (t : ℝ) := f t - f x - f₁ x * (t - x) - f₂ x * (t - x) ^ 2 / 2
  have hR (t : ℝ) (ht : t ∈ S) : HasDerivAt R (f₁ t - f₁ x - f₂ x * (t - x)) t := by
    let H := (hasDerivAt_id t).sub_const x
    convert (((h₁ t ht).sub_const (f x)).sub (H.const_mul (f₁ x))).sub
      (((H.pow 2).const_mul (f₂ x)).div_const 2) using 1
    simp only [id_eq, Nat.cast_ofNat, pow_one, mul_one]
    ring
  have H := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hR t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have hsub := Set.uIcc_subset_uIcc_left ht
      exact (linear_remainder_bound f₁ f₂ f₃ x t C hC
        (fun z hz => h₂ z (hsub hz)) (fun z hz => h₃ z (hsub hz))
        (fun z hz => hbound z (hsub hz))).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_unordered_interval ht) 2) hC))
    hx hy
  simpa [R, Real.norm_eq_abs, pow_succ, mul_assoc] using H

/-- The heat equation cancels the quadratic spatial term with the
linear variance term in a single fair-walk step. -/
private theorem smoothedNormalCDF_fair_step_error (a x s₀ s h : ℝ) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ s) :
    |(smoothedNormalCDF a s (x + h) + smoothedNormalCDF a s (x - h)) / 2 -
      smoothedNormalCDF a (s + h ^ 2) x| ≤
      (3 / (Real.sqrt (2 * Real.pi) * (Real.sqrt s₀) ^ 3)) * |h| ^ 3 +
        (68 / (Real.sqrt (2 * Real.pi) * (4 * s₀ ^ 2))) * h ^ 4 := by
  let D := Real.sqrt (2 * Real.pi)
  let C₃ := 3 / (D * (Real.sqrt s₀) ^ 3)
  let C₂ := 68 / (D * (4 * s₀ ^ 2))
  let F := smoothedNormalCDF a s
  have hs' := hs₀.trans_le hs
  have hs3 (y : ℝ) :
      |F y - F x - deriv F x * (y - x) - deriv (deriv F) x * (y - x) ^ 2 / 2| ≤
        C₃ * |y - x| ^ 3 := by
    apply quadratic_remainder_bound _ _ _ _ x y C₃ (by dsimp [C₃, D]; positivity)
    · intro t _
      exact (smoothedNormalCDF_space_deriv a s t).deriv ▸ smoothedNormalCDF_space_deriv a s t
    · intro t _
      exact (smoothedNormalCDF_second_space_deriv a s t).deriv ▸ smoothedNormalCDF_second_space_deriv a s t
    · intro t _
      exact (smoothedNormalCDF_third_space_deriv a s t).deriv ▸ smoothedNormalCDF_third_space_deriv a s t
    · intro t _
      apply (smoothedNormalCDF_third_space_deriv_bound a t s hs').trans
      apply div_le_div_of_nonneg_left (by norm_num) (by dsimp [D]; positivity)
      gcongr
  have ht2 :
      |smoothedNormalCDF a (s + h ^ 2) x - F x -
        deriv (fun t => smoothedNormalCDF a t x) s * h ^ 2| ≤ C₂ * h ^ 4 := by
    let V (t : ℝ) := -((a - x) / Real.sqrt t) * normalDensity ((a - x) / Real.sqrt t) / (2 * t)
    have ht (t : ℝ) (ht : t ∈ Set.uIcc s (s + h ^ 2)) : s ≤ t := by
      rw [Set.uIcc_of_le (by linarith [sq_nonneg h])] at ht
      exact ht.1
    have H := linear_remainder_bound (fun t => smoothedNormalCDF a t x)
      V (deriv V) s (s + h ^ 2) C₂ (by dsimp [C₂, D]; positivity)
      (fun t hm => smoothedNormalCDF_time_deriv a x t (hs'.trans_le (ht t hm)))
      (fun t hm => by
        have H := smoothedNormalCDF_time_deriv_formula_hasDerivAt a x t (hs'.trans_le (ht t hm))
        exact H.deriv ▸ H)
      (fun t hm => by
        apply (smoothedNormalCDF_time_second_bound a x t (hs'.trans_le (ht t hm))).trans
        apply div_le_div_of_nonneg_left (by norm_num) (by dsimp [D]; positivity)
        gcongr
        exact hs.trans (ht t hm))
    rw [show s + h ^ 2 - s = h ^ 2 by ring, abs_of_nonneg (sq_nonneg h), ← pow_mul] at H
    exact (smoothedNormalCDF_time_deriv a x s hs').deriv.symm ▸ H
  have hplus := abs_le.mp (hs3 (x + h))
  have hminus := abs_le.mp (hs3 (x - h))
  have htime := abs_le.mp ht2
  rw [show x + h - x = h by ring] at hplus
  rw [show x - h - x = -h by ring, abs_neg, neg_sq] at hminus
  rw [smoothedNormalCDF_heat a x s hs'] at htime
  change |(F (x + h) + F (x - h)) / 2 - smoothedNormalCDF a (s + h ^ 2) x| ≤
    C₃ * |h| ^ 3 + C₂ * h ^ 4
  exact abs_le.mpr ⟨by nlinarith only [hplus.1, hminus.1, htime.2],
    by nlinarith only [hplus.2, hminus.2, htime.1]⟩

/-- The smoothed fair-walk CDF is approximated by Gaussian smoothing with
the accumulated walk variance. -/
private theorem fairWalk_smoothedCDF_error (a x s₀ h : ℝ) (hs₀ : 0 < s₀) (k : ℕ) :
    |fairPathAverage (fun ω : Fin k → Bool => smoothedNormalCDF a s₀
      (x + h * (fairWalkDisplacement ω : ℝ))) - smoothedNormalCDF a (s₀ + (k : ℝ) * h ^ 2) x| ≤
      (k : ℝ) * ((3 / (Real.sqrt (2 * Real.pi) * (Real.sqrt s₀) ^ 3)) * |h| ^ 3 +
        (68 / (Real.sqrt (2 * Real.pi) * (4 * s₀ ^ 2))) * h ^ 4) := by
  let g (j : ℕ) (y : ℝ) := smoothedNormalCDF a (s₀ + (j : ℝ) * h ^ 2) y
  have H := fairWalk_test_error g h _ (fun j y => by
    have hj : s₀ ≤ s₀ + (j : ℝ) * h ^ 2 := le_add_of_nonneg_right (by positivity)
    have he : s₀ + ((j + 1 : ℕ) : ℝ) * h ^ 2 = (s₀ + (j : ℝ) * h ^ 2) + h ^ 2 := by
      push_cast
      ring
    simpa only [g, he] using smoothedNormalCDF_fair_step_error a y s₀ _ h hs₀ hj) k x
  simpa only [g, Nat.cast_zero, zero_mul, add_zero] using H

private theorem normalCDF_tails_le (z : ℝ) (hz : 0 < z) :
    normalCDF (-z) ≤ 1 / z ^ 2 ∧ 1 - normalCDF z ≤ 1 / z ^ 2 := by
  let μ := standardNormalMeasure
  letI : IsProbabilityMeasure μ := standardNormalMeasure_probability
  obtain ⟨_, h₂, _, _, hvar⟩ := standardNormalMeasure_moments
  let S : Set ℝ := {y | z ^ 2 ≤ y ^ 2}
  have H := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun y : ℝ => sq_nonneg y) h₂ (z ^ 2)
  rw [hvar] at H
  have hS : μ.real S ≤ 1 / z ^ 2 := (le_div_iff₀ (sq_pos_of_pos hz)).mpr (by
    rw [mul_comm]
    exact H)
  constructor
  · rw [← standardNormalMeasure_cdf]
    apply (measureReal_mono (μ := μ) (s₂ := S) ?_).trans hS
    intro y hy
    change y ≤ -z at hy
    change z ^ 2 ≤ y ^ 2
    nlinarith [sq_nonneg (y + z), mul_nonneg hz.le (show 0 ≤ -z - y by linarith)]
  · rw [← standardNormalMeasure_cdf, ← measureReal_univ_eq_one (μ := μ),
      ← measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
    apply (measureReal_mono (μ := μ) (s₂ := S) ?_).trans hS
    intro y hy
    have hy' : z < y := lt_of_not_ge hy
    change z ^ 2 ≤ y ^ 2
    exact pow_le_pow_left₀ hz.le hy'.le 2

private theorem smoothedNormalCDF_indicator_bounds (a x s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    smoothedNormalCDF (a - d) s x - s / d ^ 2 ≤ (if x ≤ a then (1 : ℝ) else 0) ∧
      (if x ≤ a then (1 : ℝ) else 0) ≤ smoothedNormalCDF (a + d) s x + s / d ^ 2 := by
  let U := d / Real.sqrt s
  have hs' := Real.sqrt_pos.mpr hs
  have hU : 0 < U := div_pos hd hs'
  have he : 1 / U ^ 2 = s / d ^ 2 := by
    dsimp [U]
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp [hs.ne', hd.ne']
  have H := normalCDF_tails_le U hU
  rw [he] at H
  have hmono : Monotone normalCDF := by
    intro u v huv
    have hb := normalCDF_sub_eq_interval huv
    apply sub_nonneg.mp
    rw [hb]
    exact setIntegral_nonneg measurableSet_Ioc (fun _ _ => normalDensity_nonneg _)
  have hnon : 0 ≤ s / d ^ 2 := by positivity
  by_cases hx : x ≤ a
  · simp only [if_pos hx]
    constructor
    · exact (sub_le_self _ hnon).trans (normalCDF_mem_Icc _).2
    · have harg : U ≤ (a + d - x) / Real.sqrt s :=
        div_le_div_of_nonneg_right (by linarith) hs'.le
      have hh := hmono harg
      unfold smoothedNormalCDF
      linarith [H.2]
  · simp only [if_neg hx]
    constructor
    · have harg : (a - d - x) / Real.sqrt s ≤ -U := by
        dsimp [U]
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [lt_of_not_ge hx]) hs'.le
      have hh := hmono harg
      unfold smoothedNormalCDF
      linarith [H.1]
    · exact add_nonneg (normalCDF_mem_Icc _).1 hnon

private def fairWalkCDF (k : ℕ) (h a : ℝ) : ℝ :=
  fairPathAverage (fun ω : Fin k → Bool => if h * (fairWalkDisplacement ω : ℝ) ≤ a then 1 else 0)

/-- A sharp threshold lies between the smoothed CDFs at thresholds shifted
by `d`, up to the Gaussian tail error. -/
private theorem fairWalkCDF_sandwich (k : ℕ) (h a s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    (fairPathAverage (fun ω : Fin k → Bool =>
      smoothedNormalCDF (a - d) s (h * (fairWalkDisplacement ω : ℝ)))) - s / d ^ 2 ≤ fairWalkCDF k h a ∧
    fairWalkCDF k h a ≤ (fairPathAverage (fun ω : Fin k → Bool =>
      smoothedNormalCDF (a + d) s (h * (fairWalkDisplacement ω : ℝ)))) + s / d ^ 2 := by
  constructor
  · have H := fairPathAverage_mono (fun ω : Fin k → Bool =>
      (smoothedNormalCDF_indicator_bounds a (h * (fairWalkDisplacement ω : ℝ)) s d hs hd).1)
    simpa only [fairWalkCDF, fairPathAverage_sub, fairPathAverage_const] using H
  · have H := fairPathAverage_mono (fun ω : Fin k → Bool =>
      (smoothedNormalCDF_indicator_bounds a (h * (fairWalkDisplacement ω : ℝ)) s d hs hd).2)
    simpa only [fairWalkCDF, fairPathAverage_add, fairPathAverage_const] using H

/-- As the mesh vanishes with total variance tending to one, the smoothed
fair-walk CDF converges to the normal CDF with the smoothing variance added. -/
private theorem fairWalk_smoothedCDF_tendsto (k : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0))
    (hv : Tendsto (fun m => (k m : ℝ) * h m ^ 2) atTop (𝓝 1))
    (a s : ℝ) (hs : 0 < s) :
    Tendsto (fun m => fairPathAverage (fun ω : Fin (k m) → Bool =>
      smoothedNormalCDF a s (h m * (fairWalkDisplacement ω : ℝ)))) atTop
      (𝓝 (normalCDF (a / Real.sqrt (s + 1)))) := by
  let C₃ := 3 / (Real.sqrt (2 * Real.pi) * (Real.sqrt s) ^ 3)
  let C₂ := 68 / (Real.sqrt (2 * Real.pi) * (4 * s ^ 2))
  let F (m : ℕ) := fairPathAverage (fun ω : Fin (k m) → Bool =>
    smoothedNormalCDF a s (h m * (fairWalkDisplacement ω : ℝ)))
  let G (m : ℕ) := smoothedNormalCDF a (s + (k m : ℝ) * h m ^ 2) 0
  have herror (m : ℕ) :
      |F m - G m| ≤ ((k m : ℝ) * h m ^ 2) * (C₃ * |h m| + C₂ * h m ^ 2) := by
    have H := fairWalk_smoothedCDF_error a 0 s (h m) hs (k m)
    simp only [zero_add] at H
    refine H.trans_eq ?_
    change (k m : ℝ) * (C₃ * |h m| ^ 3 + C₂ * h m ^ 4) =
      ((k m : ℝ) * h m ^ 2) * (C₃ * |h m| + C₂ * h m ^ 2)
    rw [show |h m| ^ 3 = |h m| * h m ^ 2 by rw [pow_succ', sq_abs]]
    ring
  have hz : Tendsto (fun m => ((k m : ℝ) * h m ^ 2) * (C₃ * |h m| + C₂ * h m ^ 2))
      atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      hv.mul (((tendsto_const_nhds (x := C₃)).mul hh.abs).add
        ((tendsto_const_nhds (x := C₂)).mul (hh.pow 2)))
  have hFG : Tendsto (fun m => F m - G m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _) herror hz
  have hG : Tendsto G atTop (𝓝 (normalCDF (a / Real.sqrt (s + 1)))) := by
    have hs' : Real.sqrt (s + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hv' := (tendsto_const_nhds (x := s)).add hv
    have hd := Real.continuous_sqrt.continuousAt.tendsto.comp hv'
    have H := ((normalCDF_hasDerivAt (a / Real.sqrt (s + 1))).continuousAt.tendsto).comp
      ((tendsto_const_nhds (x := a)).div hd hs')
    simpa [G, smoothedNormalCDF] using H
  simpa only [sub_add_cancel, zero_add, F] using hFG.add hG

/-- The fair walk converges to the standard normal law when its mesh
vanishes and its total variance tends to one. -/
private theorem fairWalkCDF_tendsto (k : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0))
    (hv : Tendsto (fun m => (k m : ℝ) * h m ^ 2) atTop (𝓝 1)) (a : ℝ) :
    Tendsto (fun m => fairWalkCDF (k m) (h m) a) atTop (𝓝 (normalCDF a)) := by
  let U (d : ℝ) := normalCDF ((a + d) / Real.sqrt (d ^ 3 + 1)) + d
  let L (d : ℝ) := normalCDF ((a - d) / Real.sqrt (d ^ 3 + 1)) - d
  have hden : Real.sqrt ((0 : ℝ) ^ 3 + 1) ≠ 0 := by norm_num
  have hc (f : ℝ → ℝ) (hf : ContinuousAt f 0) :
      ContinuousAt (fun d : ℝ => normalCDF (f d / Real.sqrt (d ^ 3 + 1))) 0 := by
    have H : ContinuousAt (fun d : ℝ => Real.sqrt (d ^ 3 + 1)) 0 := by fun_prop
    exact (normalCDF_hasDerivAt _).continuousAt.comp (hf.div H hden)
  have hU : ContinuousAt U 0 :=
    (hc (fun d => a + d) (by fun_prop)).add continuousAt_id
  have hL : ContinuousAt L 0 :=
    (hc (fun d => a - d) (by fun_prop)).sub continuousAt_id
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δU, hδU, hδU'⟩ := Metric.continuousAt_iff.mp hU (ε / 3) (by positivity)
  obtain ⟨δL, hδL, hδL'⟩ := Metric.continuousAt_iff.mp hL (ε / 3) (by positivity)
  let d := min δU δL / 2
  have hd : 0 < d := div_pos (lt_min hδU hδL) (by norm_num)
  have hdU : d < δU := by
    have h := min_le_left δU δL
    dsimp [d]
    linarith
  have hdL : d < δL := by
    have h := min_le_right δU δL
    dsimp [d]
    linarith
  have hU0 : U 0 = normalCDF a := by simp [U]
  have hL0 : L 0 = normalCDF a := by simp [L]
  have hnearU : |U d - normalCDF a| < ε / 3 := by
    rw [← hU0, ← Real.dist_eq]
    exact hδU' (x := d) (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using hdU)
  have hnearL : |L d - normalCDF a| < ε / 3 := by
    rw [← hL0, ← Real.dist_eq]
    exact hδL' (x := d) (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using hdL)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (fairWalk_smoothedCDF_tendsto k h hh hv (a + d) (d ^ 3) (by positivity))
    (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (fairWalk_smoothedCDF_tendsto k h hh hv (a - d) (d ^ 3) (by positivity))
    (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro m hm
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  simp only [Real.dist_eq, abs_lt] at h₁ h₂ hnearU hnearL ⊢
  have hsand := fairWalkCDF_sandwich (k m) (h m) a (d ^ 3) d (by positivity) hd
  have he : d ^ 3 / d ^ 2 = d := by field_simp [hd.ne']; ring
  rw [he] at hsand
  dsimp only [U] at hnearU
  dsimp only [L] at hnearL
  exact ⟨by linarith [hnearL.1, h₂.1, hsand.1], by linarith [hnearU.2, h₁.2, hsand.2]⟩

private theorem fairWalkUpCount_eq_sum (k : ℕ) (ω : Fin k → Bool) :
    fairWalkUpCount k ω = ∑ j, if ω j then (1 : ℕ) else 0 := by
  induction k with
  | zero => simp [fairWalkUpCount]
  | succ k ih =>
    rw [fairWalkUpCount, Fin.sum_univ_succ, ih]
    simp only [Fin.tail]
    exact add_comm _ _

private theorem fairWalkDisplacement_append {n k : ℕ} (p : Fin n → Bool) (q : Fin k → Bool) :
    fairWalkDisplacement (Fin.append p q) = fairWalkDisplacement p + fairWalkDisplacement q := by
  unfold fairWalkDisplacement
  simp only [fairWalkUpCount_eq_sum]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Nat.cast_add]
  ring

private theorem fairWalkDisplacement_succ {k : ℕ} (ω : Fin (k + 1) → Bool) :
    fairWalkDisplacement ω = (if ω 0 then 1 else -1) + fairWalkDisplacement (Fin.tail ω) := by
  unfold fairWalkDisplacement
  rw [fairWalkUpCount]
  cases h : ω 0 <;> simp [h] <;> omega

/-- The maximum radius controls every initial segment, including the
empty segment at the starting position. -/
private theorem fairWalk_prefix_abs_le_radius (k l : ℕ) (hl : l ≤ k) (x : ℤ)
    (ω : Fin k → Bool) :
    (x + fairWalkDisplacement (fun j : Fin l => ω (Fin.castLE hl j))).natAbs ≤
      fairWalkRadius k x ω := by
  induction k generalizing l x with
  | zero =>
    obtain rfl : l = 0 := by omega
    simp [fairWalkRadius, fairWalkDisplacement, fairWalkUpCount]
  | succ k ih =>
    cases l with
    | zero =>
      simp [fairWalkRadius, fairWalkDisplacement, fairWalkUpCount]
    | succ l =>
      have hl' : l ≤ k := by omega
      have he :
          fairWalkDisplacement (fun j : Fin (l + 1) => ω (Fin.castLE hl j)) =
            (if ω 0 then 1 else -1) +
              fairWalkDisplacement (fun j : Fin l => (Fin.tail ω) (Fin.castLE hl' j)) := by
        have htail :
            Fin.tail (fun j : Fin (l + 1) => ω (Fin.castLE hl j)) =
              (fun j : Fin l => (Fin.tail ω) (Fin.castLE hl' j)) := by
          funext j
          rfl
        rw [fairWalkDisplacement_succ, htail]
        <;> rfl
      rw [he, ← add_assoc, fairWalkRadius]
      exact (ih l hl' _ (Fin.tail ω)).trans (le_max_right _ _)

private theorem fairPath_prefix_append {n k l : ℕ} (hl : l ≤ k)
    (p : Fin n → Bool) (q : Fin k → Bool) :
    (fun j : Fin (n + l) => Fin.append p q (Fin.castLE (Nat.add_le_add_left hl n) j)) =
      Fin.append p (fun j : Fin l => q (Fin.castLE hl j)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Fin.append p q (Fin.castAdd k i) = Fin.append p _ (Fin.castAdd l i)
    simp only [Fin.append_left]
  · change Fin.append p q (Fin.natAdd n (Fin.castLE hl i)) = Fin.append p _ (Fin.natAdd n i)
    simp only [Fin.append_right]

/-- During a window after a deterministic cut, any pair of positions on
opposite sides of a threshold forces the position at the cut to be within
the maximum window displacement of that threshold. -/
private theorem fairWalk_window_crossing_imp {n k : ℕ} (p : Fin n → Bool)
    (q : Fin k → Bool) (a : ℝ) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k)
    (hc : (fairWalkDisplacement (fun v : Fin (n + i) =>
      Fin.append p q (Fin.castLE (Nat.add_le_add_left hi n) v)) : ℝ) ≤ a ∧
      a < (fairWalkDisplacement (fun v : Fin (n + j) =>
        Fin.append p q (Fin.castLE (Nat.add_le_add_left hj n) v)) : ℝ)) :
    |(fairWalkDisplacement p : ℝ) - a| ≤ (fairWalkRadius k 0 q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := hc
  rw [fairPath_prefix_append hi p q, fairWalkDisplacement_append] at hlo
  rw [fairPath_prefix_append hj p q, fairWalkDisplacement_append] at hhi
  push_cast at hlo hhi
  have hbound (l : ℕ) (hl : l ≤ k) :
      |(fairWalkDisplacement (fun v : Fin l => q (Fin.castLE hl v)) : ℝ)| ≤
        (fairWalkRadius k 0 q : ℝ) := by
    have H := fairWalk_prefix_abs_le_radius k l hl 0 q
    simp only [zero_add] at H
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast H
  have hbi := abs_le.mp (hbound i hi)
  have hbj := abs_le.mp (hbound j hj)
  exact abs_le.mpr ⟨by linarith [hbj.2], by linarith [hbi.1]⟩

/-- A capped barrier exit consumes a well-defined initial segment of the
input path, and its position change is the displacement of that segment. -/
private theorem cappedWalk_consumed_prefix (N k i : ℕ) (ω : Fin k → Bool) :
    ∃ t : ℕ, ∃ ht : t ≤ k, cappedWalkTime N 1 k i ω = (t : ℝ) ∧
      (cappedWalkPosition N k i ω : ℤ) - i =
        fairWalkDisplacement (fun j : Fin t => ω (Fin.castLE ht j)) := by
  induction k generalizing i with
  | zero =>
    exact ⟨0, le_rfl, by simp [cappedWalkTime], by
      simp [cappedWalkPosition, fairWalkDisplacement, fairWalkUpCount]⟩
  | succ k ih =>
    cases i with
    | zero =>
      exact ⟨0, by omega, by simp [cappedWalkTime], by
        simp [cappedWalkPosition, fairWalkDisplacement, fairWalkUpCount]⟩
    | succ i =>
      by_cases hN : i + 1 < N
      · let j := if ω 0 then i + 2 else i
        obtain ⟨t, ht, htime, hpos⟩ := ih j (Fin.tail ω)
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_⟩
        · rw [cappedWalkTime, if_pos hN, one_pow]
          change 1 + cappedWalkTime N 1 k j (Fin.tail ω) = _
          rw [htime]
          push_cast
          ring
        · rw [cappedWalkPosition, if_pos hN, fairWalkDisplacement_succ]
          have htail :
              Fin.tail (fun u : Fin (t + 1) => ω (Fin.castLE (Nat.succ_le_succ ht) u)) =
                fun u : Fin t => (Fin.tail ω) (Fin.castLE ht u) := by
            funext u
            rfl
          rw [htail, ← hpos]
          change (cappedWalkPosition N k j (Fin.tail ω) : ℤ) - ((i + 1 : ℕ) : ℤ) =
            (if ω 0 then 1 else -1) + ((cappedWalkPosition N k j (Fin.tail ω) : ℤ) - j)
          cases hω : ω 0 <;> simp [j, hω] <;> omega
      · exact ⟨0, by omega, by simp [cappedWalkTime, hN], by
          simp [cappedWalkPosition, hN, fairWalkDisplacement, fairWalkUpCount]⟩

/-- A contiguous block of steps of a finite path. -/
private def fairPathSlice {m : ℕ} (ω : Fin m → Bool) (start len : ℕ)
    (h : start + len ≤ m) : Fin len → Bool :=
  fun j => ω (Fin.castLE h (Fin.natAdd start j))

private theorem fairPathSlice_append {m : ℕ} (ω : Fin m → Bool) (s n k : ℕ)
    (h : s + (n + k) ≤ m) :
    Fin.append (fairPathSlice ω s n (by omega))
      (fairPathSlice ω (s + n) k (by omega)) = fairPathSlice ω s (n + k) h := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    apply congrArg ω
    apply Fin.ext
    rfl
  · rw [Fin.append_right]
    apply congrArg ω
    apply Fin.ext
    change s + n + (i : ℕ) = s + (n + (i : ℕ))
    omega

private theorem fairPathSlice_zero {l k : ℕ} (ω : Fin (l + k) → Bool) :
    fairPathSlice ω 0 l (by omega) = fun j => ω (Fin.castAdd k j) := by
  funext j
  apply congrArg ω
  apply Fin.ext
  change 0 + (j : ℕ) = j.val
  omega

/-- The displacement of two consecutive segments is the sum of their
displacements. -/
private theorem fairWalkDisplacement_slice_add {m : ℕ} (ω : Fin m → Bool) (s n k : ℕ)
    (h : s + (n + k) ≤ m) :
    fairWalkDisplacement (fairPathSlice ω s (n + k) h) =
      fairWalkDisplacement (fairPathSlice ω s n (by omega)) +
        fairWalkDisplacement (fairPathSlice ω (s + n) k (by omega)) := by
  rw [← fairPathSlice_append ω s n k h, fairWalkDisplacement_append]

/-- The capped restart reports an exact consumed prefix and returns the
next available block of steps. -/
private theorem cappedWalkRestart_segments (N l k i : ℕ) (ω : Fin (l + k) → Bool) :
    ∃ t : ℕ, ∃ ht : t ≤ k,
      (cappedWalkRestart N l k i ω).1.2 = (t : ℝ) ∧
      ((cappedWalkRestart N l k i ω).1.1 : ℤ) - i =
        fairWalkDisplacement (fairPathSlice ω 0 t (by omega)) ∧
      (cappedWalkRestart N l k i ω).2 = fairPathSlice ω t l (by omega) := by
  induction k generalizing i with
  | zero =>
    refine ⟨0, le_rfl, by simp [cappedWalkRestart], ?_, ?_⟩
    · simp [cappedWalkRestart, fairWalkDisplacement, fairWalkUpCount]
    · simp only [cappedWalkRestart, fairPathSlice_zero]
  | succ k ih =>
    cases i with
    | zero =>
      refine ⟨0, Nat.zero_le _, by simp [cappedWalkRestart], ?_, ?_⟩
      · simp [cappedWalkRestart, fairWalkDisplacement, fairWalkUpCount]
      · simp only [cappedWalkRestart, fairPathSlice_zero]
    | succ i =>
      by_cases hN : i + 1 < N
      · let j := if ω 0 then i + 2 else i
        let R := cappedWalkRestart N l k j (Fin.tail ω)
        obtain ⟨t, ht, htime, hpos, htail⟩ := ih j (Fin.tail ω)
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_, ?_⟩
        · rw [cappedWalkRestart, if_pos hN]
          change 1 + R.1.2 = _
          change R.1.2 = _ at htime
          rw [htime]
          push_cast
          ring
        · rw [cappedWalkRestart, if_pos hN, fairWalkDisplacement_succ]
          have ht₀ : 0 + t ≤ l + k := by omega
          have he : Fin.tail (fairPathSlice ω 0 (t + 1) (by omega)) =
              fairPathSlice (Fin.tail ω : Fin (l + k) → Bool) 0 t ht₀ := by
            funext v
            rfl
          rw [he, ← hpos]
          change (R.1.1 : ℤ) - ((i + 1 : ℕ) : ℤ) = (if ω 0 then 1 else -1) + ((R.1.1 : ℤ) - j)
          cases hω : ω 0 <;> simp [j, hω] <;> omega
        · rw [cappedWalkRestart, if_pos hN]
          change R.2 = _
          change R.2 = _ at htail
          rw [htail]
          funext v
          apply congrArg ω
          apply Fin.ext
          change t + (v : ℕ) + 1 = t + 1 + (v : ℕ)
          omega
      · refine ⟨0, Nat.zero_le _, by simp [cappedWalkRestart, hN], ?_, ?_⟩
        · simp [cappedWalkRestart, hN, fairWalkDisplacement, fairWalkUpCount]
        · simp only [cappedWalkRestart, if_neg hN, fairPathSlice_zero]

private theorem fairPathSlice_slice {m : ℕ} (ω : Fin m → Bool)
    (s n t l : ℕ) (h : s + n ≤ m) (h' : t + l ≤ n) :
    fairPathSlice (fairPathSlice ω s n h) t l h' =
      fairPathSlice ω (s + t) l (by omega) := by
  funext i
  apply congrArg ω
  apply Fin.ext
  change s + (t + (i : ℕ)) = s + t + (i : ℕ)
  omega

private def exitWalkBudget (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => exitWalkBudget k m + k

/-- Run a sequence of capped exits on one path. The barriers and the
state update at each exit may depend on the current state. -/
private def adaptiveCappedWalk {σ : Type*} (k : ℕ)
    (barriers : ℕ → σ → ℕ × ℕ) (update : ℕ → σ → ℕ → σ) :
    (m : ℕ) → σ → (Fin (exitWalkBudget k m) → Bool) → σ × (ℤ × ℝ)
  | 0, x, _ => (x, 0, 0)
  | m + 1, x, ω =>
    let b := barriers m x
    let r := cappedWalkRestart b.1 (exitWalkBudget k m) k b.2 ω
    let rest := adaptiveCappedWalk k barriers update m (update m x r.1.1) r.2
    (rest.1, ((r.1.1 : ℤ) - b.2) + rest.2.1, r.1.2 + rest.2.2)

/-- The total displacement of successive adaptive exits equals the
displacement of the original walk at their total elapsed step count. -/
private theorem adaptiveCappedWalk_consumed_prefix {σ : Type*} (k m : ℕ)
    (barriers : ℕ → σ → ℕ × ℕ) (update : ℕ → σ → ℕ → σ)
    (x : σ) (ω : Fin (exitWalkBudget k m) → Bool) :
    ∃ t : ℕ, ∃ ht : t ≤ exitWalkBudget k m,
      (adaptiveCappedWalk k barriers update m x ω).2.2 = (t : ℝ) ∧
      (adaptiveCappedWalk k barriers update m x ω).2.1 =
        fairWalkDisplacement (fairPathSlice ω 0 t (by omega)) := by
  induction m generalizing x with
  | zero =>
    exact ⟨0, le_rfl, by simp [adaptiveCappedWalk], by
      simp [adaptiveCappedWalk, fairWalkDisplacement, fairWalkUpCount]⟩
  | succ m ih =>
    let b := barriers m x
    let r := cappedWalkRestart b.1 (exitWalkBudget k m) k b.2 ω
    let rest := adaptiveCappedWalk k barriers update m (update m x r.1.1) r.2
    have hω : exitWalkBudget k (m + 1) = exitWalkBudget k m + k := rfl
    obtain ⟨t, ht, htime, hpos, htail⟩ := cappedWalkRestart_segments b.1 (exitWalkBudget k m) k b.2 ω
    obtain ⟨u, hu, htime', hpos'⟩ := ih (update m x r.1.1) r.2
    have htu : t + u ≤ exitWalkBudget k (m + 1) := by omega
    refine ⟨t + u, htu, ?_, ?_⟩
    · change r.1.2 + rest.2.2 = _
      change r.1.2 = _ at htime
      change rest.2.2 = _ at htime'
      rw [htime, htime', Nat.cast_add]
    · change (r.1.1 : ℤ) - b.2 + rest.2.1 = _
      change (r.1.1 : ℤ) - b.2 = _ at hpos
      change rest.2.1 = _ at hpos'
      change r.2 = _ at htail
      rw [hpos, hpos', htail, fairPathSlice_slice, fairWalkDisplacement_slice_add ω 0 t u (by omega)]
      have H : fairPathSlice ω (t + 0) u (by omega) = fairPathSlice ω (0 + t) u (by omega) := by
        funext v
        apply congrArg ω
        apply Fin.ext
        change (t + 0) + (v : ℕ) = (0 + t) + (v : ℕ)
        omega
      exact congrArg (fun q : Fin u → Bool =>
        fairWalkDisplacement (fairPathSlice ω 0 t (by omega)) + fairWalkDisplacement q) H

/-- Factor the joint law of the capped exit and the unused path for an
arbitrary test of both. -/
private theorem cappedWalkRestart_joint_average (N l k i : ℕ)
    (f : ℕ → ℝ → (Fin l → Bool) → ℝ) :
    fairPathAverage (fun ω =>
      f (cappedWalkRestart N l k i ω).1.1 (cappedWalkRestart N l k i ω).1.2
        (cappedWalkRestart N l k i ω).2) =
    fairPathAverage (fun ω : Fin k → Bool =>
      fairPathAverage (fun q : Fin l → Bool =>
        f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) q)) := by
  classical
  have he (p : ℕ) (t : ℝ) (q : Fin l → Bool) :
      f p t q = ∑ r : Fin l → Bool, f p t r * (if q = r then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (by
      intro r _ hr
      simp [Ne.symm hr])]
    simp
  have hi (r : Fin l → Bool) :
      fairPathAverage (fun q : Fin l → Bool => if q = r then (1 : ℝ) else 0) =
        1 / (2 : ℝ) ^ l := by
    unfold fairPathAverage
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) (by
      intro q _ hq
      simp [hq])]
    simp
  have hleft : (fun ω : Fin (l + k) → Bool =>
      f (cappedWalkRestart N l k i ω).1.1 (cappedWalkRestart N l k i ω).1.2
        (cappedWalkRestart N l k i ω).2) = fun ω =>
      ∑ r : Fin l → Bool, f (cappedWalkRestart N l k i ω).1.1 (cappedWalkRestart N l k i ω).1.2 r *
        (if (cappedWalkRestart N l k i ω).2 = r then (1 : ℝ) else 0) :=
    funext fun ω => he _ _ _
  rw [hleft, fairPathAverage_sum]
  have hh (r : Fin l → Bool) : (fairPathAverage fun ω =>
      f (cappedWalkRestart N l k i ω).1.1 (cappedWalkRestart N l k i ω).1.2 r *
        (if (cappedWalkRestart N l k i ω).2 = r then (1 : ℝ) else 0)) =
      (fairPathAverage fun ω => f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) r) *
        (1 / (2 : ℝ) ^ l) := by
    simpa only [hi] using cappedWalkRestart_average N l k i (fun p t => f p t r)
      (fun q => if q = r then 1 else 0)
  simp only [hh]
  have hright (ω : Fin k → Bool) :
      fairPathAverage (fun q : Fin l → Bool =>
        f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) q) =
        ∑ r : Fin l → Bool, f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) r *
          (1 / (2 : ℝ) ^ l) := by
    unfold fairPathAverage
    simp only [div_eq_mul_inv, one_mul, Finset.sum_mul]
  have hm (r : Fin l → Bool) : (fairPathAverage fun ω =>
      f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) r * (1 / (2 : ℝ) ^ l)) =
      (fairPathAverage fun ω => f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) r) *
        (1 / (2 : ℝ) ^ l) := by
    simpa only [mul_comm] using fairPathAverage_mul (1 / (2 : ℝ) ^ l)
      (fun ω => f (cappedWalkPosition N k i ω) (cappedWalkTime N 1 k i ω) r)
  simp only [hright, fairPathAverage_sum, hm]

private theorem adaptiveCappedWalk_average_succ {σ : Type*} (k m : ℕ)
    (barriers : ℕ → σ → ℕ × ℕ) (update : ℕ → σ → ℕ → σ)
    (x : σ) (f : σ × (ℤ × ℝ) → ℝ) :
    let b := barriers m x
    fairPathAverage (fun ω => f (adaptiveCappedWalk k barriers update (m + 1) x ω)) =
      fairPathAverage (fun p : Fin k → Bool =>
        let i := cappedWalkPosition b.1 k b.2 p
        let t := cappedWalkTime b.1 1 k b.2 p
        fairPathAverage (fun q =>
          let r := adaptiveCappedWalk k barriers update m (update m x i) q
          f (r.1, ((i : ℤ) - b.2) + r.2.1, t + r.2.2))) := by
  let b := barriers m x
  exact cappedWalkRestart_joint_average b.1 (exitWalkBudget k m) k b.2
    (fun i t q =>
      let r := adaptiveCappedWalk k barriers update m (update m x i) q
      f (r.1, ((i : ℤ) - b.2) + r.2.1, t + r.2.2))

private theorem fairPathAverage_castLE {r k : ℕ} (hr : r ≤ k) (g : (Fin r → Bool) → ℝ) :
    fairPathAverage (fun q : Fin k → Bool => g (fun j => q (Fin.castLE hr j))) =
      fairPathAverage g := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact fairPathAverage_prefix r l g

/-- Position in the window measured from the start of the entire path. -/
private def fairWalkWindowPosition {n k : ℕ} (p : Fin n → Bool) (q : Fin k → Bool)
    (r : ℕ) (hr : r ≤ k) : ℤ :=
  fairWalkDisplacement (fun v : Fin (n + r) =>
    Fin.append p q (Fin.castLE (Nat.add_le_add_left hr n) v))

private theorem fairWalkWindowPosition_cdf (n k r : ℕ) (hr : r ≤ k) (a : ℝ) :
    fairPathAverage (fun q : Fin k → Bool => fairPathAverage (fun p : Fin n → Bool =>
      if (fairWalkWindowPosition p q r hr : ℝ) ≤ a then (1 : ℝ) else 0)) =
      fairWalkCDF (n + r) 1 a := by
  have H (q : Fin k → Bool) (p : Fin n → Bool) :
      fairWalkWindowPosition p q r hr =
        fairWalkDisplacement (Fin.append p (fun j => q (Fin.castLE hr j))) :=
    congrArg fairWalkDisplacement (fairPath_prefix_append hr p q)
  let f (ω : Fin (n + r) → Bool) : ℝ := if (fairWalkDisplacement ω : ℝ) ≤ a then 1 else 0
  let g (q : Fin r → Bool) : ℝ := fairPathAverage (fun p : Fin n → Bool => f (Fin.append p q))
  calc
    _ = fairPathAverage (fun q : Fin k → Bool => g (fun j => q (Fin.castLE hr j))) := by
      simp only [H, g, f]
    _ = fairPathAverage g := fairPathAverage_castLE hr g
    _ = fairPathAverage f := (fairPathAverage_append f).symm
    _ = fairWalkCDF (n + r) 1 a := by simp only [fairWalkCDF, f, one_mul]

/-- Compare a stopped walk with a deterministic reference within a
window. The output must be a position in the window whenever its
timing error does not exceed `d`. The weights may include auxiliary
randomness, with the fair path as their marginal. -/
private theorem stoppedFairWalk_cdf_error {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (n k r m : ℕ) (hr : r ≤ k) (hm : 0 < m)
    (p : Ω → Fin n → Bool) (q : Ω → Fin k → Bool)
    (hfair : ∀ f : (Fin n → Bool) → (Fin k → Bool) → ℝ,
      (∑ ω, w ω * f (p ω) (q ω)) =
        fairPathAverage (fun q' : Fin k → Bool => fairPathAverage (fun p' : Fin n → Bool => f p' q')))
    (T X : Ω → ℝ) (d a : ℝ) (hd : 0 < d)
    (hwindow : ∀ ω, |T ω - 1| ≤ d → ∃ j : ℕ, ∃ hj : j ≤ k,
      X ω = (fairWalkWindowPosition (p ω) (q ω) j hj : ℝ)) :
    |(∑ ω, w ω * (if X ω ≤ a then (1 : ℝ) else 0)) - fairWalkCDF (n + r) 1 a| ≤
      (∑ ω, w ω * (T ω - 1) ^ 2) / d ^ 2 +
        (2 * ((m : ℝ) + (k : ℝ) / m) + 1) / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) := by
  classical
  let A (ω : Ω) : ℝ := if X ω ≤ a then 1 else 0
  let B (ω : Ω) : ℝ := if (fairWalkWindowPosition (p ω) (q ω) r hr : ℝ) ≤ a then 1 else 0
  let C (ω : Ω) : ℝ := if |(fairWalkDisplacement (p ω) : ℝ) - a| ≤ fairWalkRadius k 0 (q ω)
    then 1 else 0
  have hC (ω : Ω) : 0 ≤ C ω := by dsimp only [C]; split <;> norm_num
  have htim (ω : Ω) : 0 ≤ (T ω - 1) ^ 2 / d ^ 2 := by positivity
  have hone (ω : Ω) (hfar : ¬ |T ω - 1| ≤ d) : 1 ≤ (T ω - 1) ^ 2 / d ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    rw [one_mul, ← sq_abs (T ω - 1)]
    exact pow_le_pow_left₀ hd.le (le_of_lt (lt_of_not_ge hfar)) 2
  have hp (ω : Ω) : |A ω - B ω| ≤ (T ω - 1) ^ 2 / d ^ 2 + C ω := by
    by_cases ha : X ω ≤ a <;>
      by_cases hb : (fairWalkWindowPosition (p ω) (q ω) r hr : ℝ) ≤ a <;>
      simp only [A, B, ha, hb, if_true, if_false, sub_self, abs_zero, sub_zero, abs_one,
        zero_sub, abs_neg]
    · exact add_nonneg (htim ω) (hC ω)
    · by_cases ht : |T ω - 1| ≤ d
      · obtain ⟨j, hj, hX⟩ := hwindow ω ht
        have hh := fairWalk_window_crossing_imp (p ω) (q ω) a j r hj hr
          ⟨hX ▸ ha, lt_of_not_ge hb⟩
        rw [show C ω = 1 from if_pos hh]
        linarith [htim ω]
      · linarith [hone ω ht, hC ω]
    · by_cases ht : |T ω - 1| ≤ d
      · obtain ⟨j, hj, hX⟩ := hwindow ω ht
        have hh := fairWalk_window_crossing_imp (p ω) (q ω) a r j hr hj
          ⟨hb, hX ▸ lt_of_not_ge ha⟩
        rw [show C ω = 1 from if_pos hh]
        linarith [htim ω]
      · linarith [hone ω ht, hC ω]
    · exact add_nonneg (htim ω) (hC ω)
  have hB : (∑ ω, w ω * B ω) = fairWalkCDF (n + r) 1 a := by
    exact (hfair (fun p' q' => if (fairWalkWindowPosition p' q' r hr : ℝ) ≤ a then 1 else 0)).trans
      (fairWalkWindowPosition_cdf n k r hr a)
  have hC' : (∑ ω, w ω * C ω) ≤
      (2 * ((m : ℝ) + (k : ℝ) / m) + 1) / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) := by
    exact (hfair (fun p' q' => if |(fairWalkDisplacement p' : ℝ) - a| ≤ fairWalkRadius k 0 q'
      then 1 else 0)).trans_le (fairWalk_window_threshold_le n k m hm a)
  change |(∑ ω, w ω * A ω) - fairWalkCDF (n + r) 1 a| ≤ _
  rw [← hB, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ ω, |w ω * (A ω - B ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω * ((T ω - 1) ^ 2 / d ^ 2 + C ω) := by
      exact Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (hw ω)]
        exact mul_le_mul_of_nonneg_left (hp ω) (hw ω)
    _ ≤ _ := by
      have hsum : (∑ ω, w ω * (T ω - 1) ^ 2 / d ^ 2) =
          (∑ ω, w ω * (T ω - 1) ^ 2) / d ^ 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, hsum]
      simpa only [mul_add, ← mul_div_assoc] using
        add_le_add_left hC' ((∑ ω, w ω * (T ω - 1) ^ 2) / d ^ 2)

private theorem fairWalk_window_bound_choose (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) + (k : ℝ) / m ≤ 2 * Real.sqrt k + 1 := by
  let m := max 1 ⌈Real.sqrt k⌉₊
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hms : Real.sqrt k ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈Real.sqrt k⌉₊))
  have hupper : (m : ℝ) ≤ Real.sqrt k + 1 := by
    have hceil : (⌈Real.sqrt (k : ℝ)⌉₊ : ℝ) ≤ Real.sqrt k + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    simpa only [m, Nat.cast_max, Nat.cast_one] using
      max_le (show (1 : ℝ) ≤ Real.sqrt (k : ℝ) + 1 by
        linarith [Real.sqrt_nonneg (k : ℝ)]) hceil
  have hk : (k : ℝ) / m ≤ Real.sqrt k := by
    apply (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
    calc
      (k : ℝ) = Real.sqrt k * Real.sqrt k := by
        rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hms (Real.sqrt_nonneg _)
  exact ⟨m, hm, by linarith⟩

/-- Last lattice time at or before the given real time. -/
private def fairWalkGridIndex (h u : ℝ) : ℕ := ⌊u / h ^ 2⌋₊

private theorem fairWalkGridIndex_bounds (h u : ℝ) (hh : 0 < h) (hu : 0 ≤ u) :
    (fairWalkGridIndex h u : ℝ) * h ^ 2 ≤ u ∧
      u < (fairWalkGridIndex h u : ℝ) * h ^ 2 + h ^ 2 := by
  have hp := sq_pos_of_pos hh
  have hn := Nat.floor_le (div_nonneg hu hp.le)
  have hn' := Nat.lt_floor_add_one (u / h ^ 2)
  exact ⟨(le_div_iff₀ hp).mp hn, by
    have H := (div_lt_iff₀ hp).mp hn'
    unfold fairWalkGridIndex
    linarith⟩

private theorem fairWalkGridIndex_mono (h : ℝ) : Monotone (fairWalkGridIndex h) :=
  fun _ _ hu => Nat.floor_mono (div_le_div_of_nonneg_right hu (sq_nonneg h))

private theorem fairWalkGridIndex_window (h δ : ℝ) (hh : 0 < h)
    (t : ℕ) (ht : |(t : ℝ) * h ^ 2 - 1| ≤ δ) :
    fairWalkGridIndex h (1 - δ) ≤ t ∧ t ≤ fairWalkGridIndex h (1 + δ) := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hp := sq_pos_of_pos hh
  have hl : (1 - δ) / h ^ 2 ≤ t := (div_le_iff₀ hp).mpr (by linarith)
  have hu : (t : ℝ) ≤ (1 + δ) / h ^ 2 := (le_div_iff₀ hp).mpr (by linarith)
  unfold fairWalkGridIndex
  exact ⟨by simpa only [Nat.floor_natCast] using Nat.floor_mono hl,
    by simpa only [Nat.floor_natCast] using Nat.floor_mono hu⟩

private theorem fairWalkGridIndex_variance_tendsto (h : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hzero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => (fairWalkGridIndex (h i) 1 : ℝ) * h i ^ 2) atTop (𝓝 1) := by
  have hhi : Tendsto (fun i => h i ^ 2) atTop (𝓝 0) := by simpa using hzero.pow 2
  have herr : Tendsto (fun i => 1 - (fairWalkGridIndex (h i) 1 : ℝ) * h i ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun i => sub_nonneg.mpr (fairWalkGridIndex_bounds _ _ (hh i) zero_le_one).1)
      (fun i => by linarith [(fairWalkGridIndex_bounds _ _ (hh i) zero_le_one).2]) hhi
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr

/-- On the lattice window of physical radius `e ^ 2` around time one,
the crossing term is at most a constant times `e`. -/
private theorem fairWalkGridIndex_crossing_bound (h e : ℝ) (hh : 0 < h)
    (hhe : h ≤ e) (he : e ≤ 1 / 2) :
    let n := fairWalkGridIndex h (1 - e ^ 2)
    let k := fairWalkGridIndex h (1 + e ^ 2) - n
    (4 * Real.sqrt k + 3) / Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) ≤ 22 * e := by
  let n := fairWalkGridIndex h (1 - e ^ 2)
  let N := fairWalkGridIndex h (1 + e ^ 2)
  let k := N - n
  have he₀ : 0 < e := hh.trans_le hhe
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - e)]
  have hh2 : h ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hh.le hhe 2
  have hn : (1 / 2 : ℝ) ≤ (n : ℝ) * h ^ 2 := by
    have H := (fairWalkGridIndex_bounds h (1 - e ^ 2) hh (by linarith)).2
    change 1 - e ^ 2 < (n : ℝ) * h ^ 2 + h ^ 2 at H
    linarith
  have hnN : n ≤ N := fairWalkGridIndex_mono h (by linarith [sq_nonneg e])
  have hks : (k : ℝ) * h ^ 2 ≤ 3 * e ^ 2 := by
    have H := (fairWalkGridIndex_bounds h (1 + e ^ 2) hh (by positivity)).1
    have H' := (fairWalkGridIndex_bounds h (1 - e ^ 2) hh (by linarith)).2
    change (N : ℝ) * h ^ 2 ≤ _ at H
    change _ < (n : ℝ) * h ^ 2 + h ^ 2 at H'
    change ((N - n : ℕ) : ℝ) * h ^ 2 ≤ _
    rw [Nat.cast_sub hnN]
    linarith
  have hnum : Real.sqrt k * h ≤ 2 * e := by
    have hsq : (Real.sqrt k * h) ^ 2 ≤ (2 * e) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [hks, sq_nonneg e]
    exact le_of_sq_le_sq hsq (by positivity)
  let s := ((n / 2 : ℕ) : ℝ) + 1
  have hs : (1 / 4 : ℝ) ≤ s * h ^ 2 := by
    have hhalf : (n : ℝ) ≤ 2 * s := by
      dsimp [s]
      exact_mod_cast (show n ≤ 2 * (n / 2 + 1) by omega)
    have H : (1 / 2 : ℝ) ≤ 2 * (s * h ^ 2) := calc
      _ ≤ (n : ℝ) * h ^ 2 := hn
      _ ≤ (2 * s) * h ^ 2 := mul_le_mul_of_nonneg_right hhalf (sq_nonneg h)
      _ = _ := by ring
    linarith only [H]
  have hden : (1 / 2 : ℝ) ≤ Real.sqrt s * h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by dsimp [s]; positivity)]
    nlinarith
  change (4 * Real.sqrt k + 3) / Real.sqrt s ≤ 22 * e
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by dsimp [s]; positivity))).mpr
  apply le_of_mul_le_mul_right _ hh
  have H := mul_le_mul_of_nonneg_left hden (show 0 ≤ 22 * e by positivity)
  nlinarith only [H, hnum, hhe]

/-- The probability-level comparison on the physical time grid. The
sampled path may include auxiliary randomness, encoded by the weights. -/
private theorem latticeStoppedWalk_cdf_error {Ω : Type*} [Fintype Ω] (L : ℕ)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (W : Ω → Fin L → Bool)
    (hfair : ∀ f : (Fin L → Bool) → ℝ, (∑ ω, w ω * f (W ω)) = fairPathAverage f)
    (T : Ω → ℕ) (hT : ∀ ω, T ω ≤ L) (h e a : ℝ) (hh : 0 < h) (hhe : h ≤ e)
    (he : e ≤ 1 / 2) (hL : fairWalkGridIndex h (1 + e ^ 2) ≤ L) :
    |(∑ ω, w ω * (if h * (fairWalkDisplacement (fun j : Fin (T ω) =>
      W ω (Fin.castLE (hT ω) j)) : ℝ) ≤ a then (1 : ℝ) else 0)) -
      fairWalkCDF (fairWalkGridIndex h 1) h a| ≤
      (∑ ω, w ω * (((T ω : ℝ) * h ^ 2) - 1) ^ 2) / e ^ 4 + 22 * e := by
  classical
  let n := fairWalkGridIndex h (1 - e ^ 2)
  let N := fairWalkGridIndex h (1 + e ^ 2)
  let K := fairWalkGridIndex h 1
  let k := N - n
  let r := K - n
  have hnK : n ≤ K := fairWalkGridIndex_mono h (by linarith [sq_nonneg e])
  have hKN : K ≤ N := fairWalkGridIndex_mono h (by linarith [sq_nonneg e])
  have hr : r ≤ k := by dsimp [r, k]; omega
  have hnkr : n + r = K := by dsimp [r]; omega
  have hnL : n + k ≤ L := by dsimp [k]; omega
  let p (ω : Ω) : Fin n → Bool := fun j => W ω (Fin.castLE hnL (Fin.castAdd k j))
  let q (ω : Ω) : Fin k → Bool := fun j => W ω (Fin.castLE hnL (Fin.natAdd n j))
  have hpq (ω : Ω) : Fin.append (p ω) (q ω) = fun j => W ω (Fin.castLE hnL j) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left (p ω) (q ω) i
    · exact Fin.append_right (p ω) (q ω) i
  have hpq' (f : (Fin n → Bool) → (Fin k → Bool) → ℝ) :
      (∑ ω, w ω * f (p ω) (q ω)) =
        fairPathAverage (fun q' : Fin k → Bool => fairPathAverage (fun p' : Fin n → Bool => f p' q')) := by
    let g (v : Fin (n + k) → Bool) := f (fun j => v (Fin.castAdd k j)) (fun j => v (Fin.natAdd n j))
    calc
      _ = fairPathAverage (fun v : Fin L → Bool => g (fun j => v (Fin.castLE hnL j))) := hfair _
      _ = fairPathAverage g := fairPathAverage_castLE hnL g
      _ = _ := by rw [fairPathAverage_append]; simp only [g, Fin.append_left, Fin.append_right]
  let X (ω : Ω) := (fairWalkDisplacement (fun j : Fin (T ω) => W ω (Fin.castLE (hT ω) j)) : ℝ)
  have hwin (ω : Ω) (ht : |(T ω : ℝ) * h ^ 2 - 1| ≤ e ^ 2) :
      ∃ v : ℕ, ∃ hv : v ≤ k, X ω = (fairWalkWindowPosition (p ω) (q ω) v hv : ℝ) := by
    obtain ⟨hlo, hhi⟩ := fairWalkGridIndex_window h (e ^ 2) hh (T ω) ht
    change n ≤ T ω at hlo
    change T ω ≤ N at hhi
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hlo
    have hvk : v ≤ k := by dsimp [k]; omega
    refine ⟨v, hvk, ?_⟩
    unfold X fairWalkWindowPosition
    rw [hpq]
    have H' (t : ℕ) (htL : t ≤ L) (heq : t = n + v) :
        fairWalkDisplacement (fun j : Fin t => W ω (Fin.castLE htL j)) =
        fairWalkDisplacement (fun j : Fin (n + v) =>
          W ω (Fin.castLE hnL (Fin.castLE (Nat.add_le_add_left hvk n) j))) := by
      subst t
      rfl
    exact_mod_cast H' (T ω) (hT ω) hv
  obtain ⟨m, hm, hm'⟩ := fairWalk_window_bound_choose k
  have he' : 0 < e := hh.trans_le hhe
  have H := stoppedFairWalk_cdf_error w hw n k r m hr hm p q hpq'
    (fun ω => (T ω : ℝ) * h ^ 2) X (e ^ 2) (a / h) (sq_pos_of_pos he') hwin
  have hRef : fairWalkCDF (n + r) 1 (a / h) = fairWalkCDF K h a := by
    rw [hnkr]
    simp only [fairWalkCDF, one_mul, le_div_iff₀ hh, mul_comm h]
  have hDX (ω : Ω) : X ω ≤ a / h ↔ h * X ω ≤ a := by rw [le_div_iff₀ hh, mul_comm h]
  simp only [hRef, hDX, ← pow_mul, Nat.reduceMul] at H
  have hb : (2 * ((m : ℝ) + (k : ℝ) / m) + 1) /
      Real.sqrt (((n / 2 : ℕ) : ℝ) + 1) ≤ 22 * e := by
    apply le_trans _ (fairWalkGridIndex_crossing_bound h e hh hhe he)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith
  exact H.trans (add_le_add_left hb _)

/-- A local exit choice is either a zero increment, or a pair of
positive and negative increment labels. -/
private abbrev LatticeExitChoice (ι : Type*) := ι ⊕ (ι × ι)

private def latticeExitBarriers {ι : Type*} (z : ι → ℤ) : LatticeExitChoice ι → ℕ × ℕ
  | .inl _ => (0, 0)
  | .inr (i, j) => ((-z j).toNat + (z i).toNat, (-z j).toNat)

private def latticeExitLabel {ι : Type*} (z : ι → ℤ) : LatticeExitChoice ι → ℕ → ι
  | .inl i, _ => i
  | .inr (i, j), p => if p = (latticeExitBarriers z (.inr (i, j))).1 then i else j

private def latticeExitAverage {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (w : LatticeExitChoice ι → ℝ) (h : ℝ) (k : ℕ)
    (f : ι → ℝ → ℝ) : ℝ :=
  ∑ c, w c * fairPathAverage (fun p : Fin k → Bool =>
    let b := latticeExitBarriers z c
    f (latticeExitLabel z c (cappedWalkPosition b.1 k b.2 p)) (cappedWalkTime b.1 h k b.2 p))

/-- Normalize the finite exit choices to a probability law. Its limiting
label law is uniform, and its elapsed-time moments match or are bounded
by the corresponding increment moments. -/
private theorem latticeExitAverage_limits {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℤ) (h : ℝ) (hh : 0 < h) (hz : ∑ i, (z i : ℝ) * h = 0) :
    ∃ w : LatticeExitChoice ι → ℝ, (∀ c, 0 ≤ w c) ∧ (∑ c, w c) = 1 ∧
      (∀ i, w (.inl i) ≠ 0 → z i = 0) ∧
      (∀ i j, w (.inr (i, j)) ≠ 0 → 0 < z i ∧ z j < 0) ∧
      (∀ f : ι → ℝ, Tendsto (fun k => latticeExitAverage z w h k (fun i _ => f i))
        atTop (𝓝 ((∑ i, f i) / Fintype.card ι))) ∧
      Tendsto (fun k => latticeExitAverage z w h k (fun _ t => t))
        atTop (𝓝 ((∑ i, ((z i : ℝ) * h) ^ 2) / Fintype.card ι)) ∧
      ∃ q : ℝ, q ≤ (5 / 3 : ℝ) * ((∑ i, ((z i : ℝ) * h) ^ 4) / Fintype.card ι) ∧
        Tendsto (fun k => latticeExitAverage z w h k (fun _ t => t ^ 2)) atTop (𝓝 q) := by
  classical
  obtain ⟨v, hv, hlaw, htime, q, hq, htime₂⟩ := cappedWalk_centeredLaw_limits z h hh hz
  let x := fun i => (z i : ℝ) * h
  let C : ℝ := Fintype.card ι
  have hC : 0 < C := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  let V : LatticeExitChoice ι → ℝ
    | .inl i => if x i = 0 then 1 else 0
    | .inr (i, j) => if 0 < x i ∧ x j < 0 then v i j else 0
  let w (c : LatticeExitChoice ι) := V c / C
  have hw (c : LatticeExitChoice ι) : 0 ≤ w c := by
    apply div_nonneg _ hC.le
    cases c with
    | inl i => dsimp [V]; split <;> norm_num
    | inr p => rcases p with ⟨i, j⟩; dsimp [V]; split <;> simp [hv]
  have hsum (F : LatticeExitChoice ι → ℝ) :
      (∑ c, w c * F c) =
        ((∑ i ∈ Finset.univ.filter (fun i => x i = 0), F (.inl i)) +
          ∑ i ∈ Finset.univ.filter (fun i => 0 < x i),
            ∑ j ∈ Finset.univ.filter (fun j => x j < 0), v i j * F (.inr (i, j))) / C := by
    have hzero : (∑ i, V (.inl i) * F (.inl i)) =
        ∑ i ∈ Finset.univ.filter (fun i => x i = 0), F (.inl i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i = 0 <;> simp [V, hi]
    have hpair : (∑ i, ∑ j, V (.inr (i, j)) * F (.inr (i, j))) =
        ∑ i ∈ Finset.univ.filter (fun i => 0 < x i),
          ∑ j ∈ Finset.univ.filter (fun j => x j < 0), v i j * F (.inr (i, j)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < x i
      · simp only [hi, if_true, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : x j < 0 <;> simp [V, hi, hj]
      · simp [V, hi]
    simp only [w, div_eq_mul_inv, mul_right_comm _ C⁻¹, ← Finset.sum_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hzero, hpair]
  have hlabel (f : ι → ℝ) :
      Tendsto (fun k => latticeExitAverage z w h k (fun i _ => f i)) atTop (𝓝 ((∑ i, f i) / C)) := by
    unfold latticeExitAverage
    simp only [hsum, latticeExitBarriers, latticeExitLabel, fairPathAverage_const]
    exact (hlaw f).div_const C
  have hnorm : (∑ c, w c) = 1 := by
    have H := hlabel (fun _ => 1)
    simp only [latticeExitAverage, fairPathAverage_const, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at H
    rw [show (Fintype.card ι : ℝ) = C from rfl, div_self hC.ne'] at H
    exact tendsto_nhds_unique tendsto_const_nhds H
  have hzero (k : ℕ) (p : Fin k → Bool) : cappedWalkTime 0 h k 0 p = 0 := by
    cases k <;> rfl
  refine ⟨w, hw, hnorm, ?_, ?_, hlabel, ?_, q / C, ?_, ?_⟩
  · intro i hi
    by_cases hzi : z i = 0
    · exact hzi
    · have hx : x i ≠ 0 := mul_ne_zero (by exact_mod_cast hzi) hh.ne'
      exact (hi (by simp [w, V, hx])).elim
  · intro i j hij
    by_cases hp : 0 < x i ∧ x j < 0
    · exact ⟨by exact_mod_cast (pos_of_mul_pos_left hp.1 hh.le : 0 < (z i : ℝ)),
        by exact_mod_cast (neg_of_mul_neg_left hp.2 hh.le : (z j : ℝ) < 0)⟩
    · exact (hij (by simp [w, V, hp])).elim
  · unfold latticeExitAverage
    simp only [hsum, latticeExitBarriers, hzero, fairPathAverage_const,
      Finset.sum_const_zero, zero_add]
    exact htime.div_const C
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hq hC.le
  · unfold latticeExitAverage
    simp only [hsum, latticeExitBarriers, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      fairPathAverage_const, Finset.sum_const_zero, zero_add]
    exact htime₂.div_const C

private theorem cappedWalkTime_scale (N k i : ℕ) (h : ℝ) (p : Fin k → Bool) :
    cappedWalkTime N h k i p = h ^ 2 * cappedWalkTime N 1 k i p := by
  induction k generalizing i with
  | zero => simp [cappedWalkTime]
  | succ k ih =>
    cases i with
    | zero => simp [cappedWalkTime]
    | succ i =>
      by_cases hi : i + 1 < N
      · simp only [cappedWalkTime, if_pos hi, ih, one_pow, mul_add, mul_one]
      · simp [cappedWalkTime, hi]

/-- Run the selected exits on one path and record the product of the
conditional choice weights along the visited states. -/
private def weightedAdaptiveWalk {σ ι : Type*} (k : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) :
    (m : ℕ) → σ → (Fin m → ι) → (Fin (exitWalkBudget k m) → Bool) → (σ × ℤ × ℝ) × ℝ
  | 0, x, _, _ => ((x, 0, 0), 1)
  | m + 1, x, c, ω =>
    let b := barriers m x (c 0)
    let r := cappedWalkRestart b.1 (exitWalkBudget k m) k b.2 ω
    let u := weightedAdaptiveWalk k weight barriers update m (update m x (c 0) r.1.1)
      (Fin.tail c) r.2
    ((u.1.1, ((r.1.1 : ℤ) - b.2) + u.1.2.1, r.1.2 + u.1.2.2), weight m x (c 0) * u.2)

private theorem weightedAdaptiveWalk_weight_nonneg {σ ι : Type*} (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x c, 0 ≤ weight j x c)
    (x : σ) (c : Fin m → ι) (ω : Fin (exitWalkBudget k m) → Bool) :
    0 ≤ (weightedAdaptiveWalk k weight barriers update m x c ω).2 := by
  induction m generalizing x with
  | zero => exact zero_le_one
  | succ m ih =>
    rw [weightedAdaptiveWalk]
    exact mul_nonneg (hw _ _ _) (ih _ _ _)

/-- Summing the conditional choice weights over all choice sequences
gives one for every fixed fair path. -/
private theorem weightedAdaptiveWalk_weight_sum {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x, ∑ c, weight j x c = 1)
    (x : σ) (ω : Fin (exitWalkBudget k m) → Bool) :
    (∑ c : Fin m → ι, (weightedAdaptiveWalk k weight barriers update m x c ω).2) = 1 := by
  classical
  induction m generalizing x with
  | zero => simp [weightedAdaptiveWalk]
  | succ m ih =>
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ => ι)
    have he (p : ι × (Fin m → ι)) : e p = Fin.cons p.1 p.2 := rfl
    let f (c : Fin (m + 1) → ι) := (weightedAdaptiveWalk k weight barriers update (m + 1) x c ω).2
    change ∑ c, f c = 1
    rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit (c : ι) : (∑ d : Fin m → ι, f (e (c, d))) = weight m x c := by
      simp only [f, he, weightedAdaptiveWalk, Fin.cons_zero, Fin.tail_cons,
        ← Finset.mul_sum, ih, mul_one]
    rw [show (∑ p : ι, ∑ d : Fin m → ι, f (e (p, d))) = ∑ p, weight m x p by
      exact Finset.sum_congr rfl fun p _ => hsplit p, hw]

/-- Include the weight of the uniform fair path in the finite joint law. -/
private def weightedAdaptiveWalkProbability {σ ι : Type*} (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (x : σ)
    (p : (Fin (exitWalkBudget k m) → Bool) × (Fin m → ι)) : ℝ :=
  (weightedAdaptiveWalk k weight barriers update m x p.2 p.1).2 / (2 : ℝ) ^ exitWalkBudget k m

private theorem weightedAdaptiveWalkProbability_nonneg {σ ι : Type*} (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x c, 0 ≤ weight j x c) (x : σ)
    (p : (Fin (exitWalkBudget k m) → Bool) × (Fin m → ι)) :
    0 ≤ weightedAdaptiveWalkProbability k m weight barriers update x p :=
  div_nonneg (weightedAdaptiveWalk_weight_nonneg k m weight barriers update hw x p.2 p.1)
    (by positivity)

private theorem weightedAdaptiveWalkProbability_fair {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x, ∑ c, weight j x c = 1)
    (x : σ) (f : (Fin (exitWalkBudget k m) → Bool) → ℝ) :
    (∑ p : (Fin (exitWalkBudget k m) → Bool) × (Fin m → ι),
      weightedAdaptiveWalkProbability k m weight barriers update x p * f p.1) =
      fairPathAverage f := by
  unfold weightedAdaptiveWalkProbability fairPathAverage
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, mul_right_comm _ ((2 : ℝ) ^ exitWalkBudget k m)⁻¹]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_mul, ← Finset.sum_mul, weightedAdaptiveWalk_weight_sum k m weight barriers update hw,
    one_mul]

private theorem weightedAdaptiveWalk_eq_adaptive {σ ι : Type*} (d : ι) (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ)
    (x : σ) (c : Fin m → ι) (ω : Fin (exitWalkBudget k m) → Bool) :
    let R := adaptiveCappedWalk k
      (fun j (s : σ × List ι) => barriers j s.1 (s.2.headD d))
      (fun j (s : σ × List ι) i => (update j s.1 (s.2.headD d) i, s.2.tail))
      m (x, List.ofFn c) ω
    (weightedAdaptiveWalk k weight barriers update m x c ω).1 =
      (R.1.1, R.2.1, R.2.2) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [List.ofFn_succ, List.headD_cons, List.tail_cons, weightedAdaptiveWalk,
      adaptiveCappedWalk]
    rw [ih]
    rfl

private theorem weightedAdaptiveWalk_consumed_prefix {σ ι : Type*} (d : ι) (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ)
    (x : σ) (c : Fin m → ι) (ω : Fin (exitWalkBudget k m) → Bool) :
    ∃ t : ℕ, ∃ ht : t ≤ exitWalkBudget k m,
      (weightedAdaptiveWalk k weight barriers update m x c ω).1.2.2 = (t : ℝ) ∧
      (weightedAdaptiveWalk k weight barriers update m x c ω).1.2.1 =
        fairWalkDisplacement (fairPathSlice ω 0 t (by omega)) := by
  rw [weightedAdaptiveWalk_eq_adaptive d]
  exact adaptiveCappedWalk_consumed_prefix k m
    (fun j (s : σ × List ι) => barriers j s.1 (s.2.headD d))
    (fun j (s : σ × List ι) i => (update j s.1 (s.2.headD d) i, s.2.tail))
    (x, List.ofFn c) ω

private def weightedAdaptiveWalkAverage {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (x : σ) (f : σ × ℤ × ℝ → ℝ) : ℝ :=
  fairPathAverage (fun ω => ∑ c : Fin m → ι,
    let R := weightedAdaptiveWalk k weight barriers update m x c ω
    R.2 * f R.1)

/-- The finite mixed walk can be evaluated by conditioning on the first
choice and capped exit, then averaging over a fresh path for the rest. -/
private theorem weightedAdaptiveWalkAverage_succ {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (x : σ) (f : σ × ℤ × ℝ → ℝ) :
    weightedAdaptiveWalkAverage k (m + 1) weight barriers update x f =
      ∑ c, weight m x c * fairPathAverage (fun p : Fin k → Bool =>
        let b := barriers m x c
        let i := cappedWalkPosition b.1 k b.2 p
        let t := cappedWalkTime b.1 1 k b.2 p
        weightedAdaptiveWalkAverage k m weight barriers update (update m x c i)
          (fun s => f (s.1, ((i : ℤ) - b.2) + s.2.1, t + s.2.2))) := by
  classical
  let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ => ι)
  have he (p : ι × (Fin m → ι)) : e p = Fin.cons p.1 p.2 := rfl
  let F (ω : Fin (exitWalkBudget k (m + 1)) → Bool) (d : Fin (m + 1) → ι) :=
    let R := weightedAdaptiveWalk k weight barriers update (m + 1) x d ω
    R.2 * f R.1
  let G (c : ι) (i : ℕ) (t : ℝ) (q : Fin (exitWalkBudget k m) → Bool) :=
    ∑ d : Fin m → ι,
      let u := weightedAdaptiveWalk k weight barriers update m (update m x c i) d q
      u.2 * f (u.1.1, ((i : ℤ) - (barriers m x c).2) + u.1.2.1, t + u.1.2.2)
  have hsplit (ω : Fin (exitWalkBudget k (m + 1)) → Bool) :
      (∑ d, F ω d) = ∑ c, weight m x c *
        let b := barriers m x c
        let r := cappedWalkRestart b.1 (exitWalkBudget k m) k b.2 ω
        G c r.1.1 r.1.2 r.2 := by
    rw [← Fintype.sum_equiv e (fun p => F ω (e p)) (F ω) (fun _ => rfl), Fintype.sum_prod_type]
    simp only [F, he, weightedAdaptiveWalk, Fin.cons_zero, Fin.tail_cons, G,
      mul_assoc, ← Finset.mul_sum]
  change fairPathAverage (fun ω => ∑ d, F ω d) = _
  simp only [hsplit, fairPathAverage_sum, fairPathAverage_mul]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (weight m x c * ·)
  let b := barriers m x c
  exact cappedWalkRestart_joint_average b.1 (exitWalkBudget k m) k b.2 (G c)

private theorem cappedWalkPosition_interior_tendsto (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) :
    Tendsto (fun k => fairPathAverage (fun p : Fin k → Bool =>
      if 0 < cappedWalkPosition N k i p ∧ cappedWalkPosition N k i p < N then (1 : ℝ) else 0))
      atTop (𝓝 0) := by
  let U (k : ℕ) (p : Fin k → Bool) : ℝ := if cappedWalkPosition N k i p = N then 1 else 0
  let L (k : ℕ) (p : Fin k → Bool) : ℝ := if cappedWalkPosition N k i p = 0 then 1 else 0
  let I (k : ℕ) (p : Fin k → Bool) : ℝ :=
    if 0 < cappedWalkPosition N k i p ∧ cappedWalkPosition N k i p < N then 1 else 0
  have hsum (k : ℕ) (p : Fin k → Bool) : I k p = 1 - (U k p + L k p) := by
    have hp := cappedWalkPosition_le N k i hi p
    by_cases h₀ : cappedWalkPosition N k i p = 0
    · simp [I, U, L, h₀, (Nat.ne_of_gt hN).symm]
    · by_cases hN' : cappedWalkPosition N k i p = N
      · simp [I, U, L, h₀, hN', Nat.ne_of_gt hN]
      · have H : 0 < cappedWalkPosition N k i p ∧ cappedWalkPosition N k i p < N :=
          ⟨by omega, by omega⟩
        simp [I, U, L, h₀, hN', H]
  have he (k : ℕ) : fairPathAverage (I k) = 1 - (fairPathAverage (U k) + fairPathAverage (L k)) := by
    rw [show I k = (fun p => 1 - (U k p + L k p)) from funext (hsum k)]
    simp only [fairPathAverage_sub, fairPathAverage_add, fairPathAverage_const]
  obtain ⟨hU, hL⟩ := cappedWalkPosition_boundary_tendsto N i hN hi
  have H := (tendsto_const_nhds (x := (1 : ℝ))).sub (hU.add hL)
  change Tendsto (fun k => 1 - (fairPathAverage (U k) + fairPathAverage (L k))) atTop _ at H
  rw [show (1 : ℝ) - ((i : ℝ) / N + (1 - (i : ℝ) / N)) = 0 by ring] at H
  simpa only [← he, I] using H

/-- If the chosen pair reaches a barrier, the signed displacement is
exactly the lattice increment associated with the reported label. -/
private theorem latticeExit_displacement_of_boundary {ι : Type*} (z : ι → ℤ)
    (c : LatticeExitChoice ι) (p : ℕ)
    (hz : ∀ i, c = .inl i → z i = 0)
    (hp : ∀ i j, c = .inr (i, j) → 0 < z i ∧ z j < 0)
    (hb : p = 0 ∨ p = (latticeExitBarriers z c).1) :
    (p : ℤ) - (latticeExitBarriers z c).2 = z (latticeExitLabel z c p) := by
  cases c with
  | inl i =>
    have h := hz i rfl
    have hp0 : p = 0 := hb.elim id id
    simp [latticeExitBarriers, latticeExitLabel, h, hp0]
  | inr ij =>
    rcases ij with ⟨i, j⟩
    obtain ⟨hi, hj⟩ := hp i j rfl
    have ha : ((-z j).toNat : ℤ) = -z j := Int.toNat_of_nonneg (by omega)
    have hB : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.le
    have hN : 0 < (-z j).toNat + (z i).toNat := by omega
    rcases hb with hb | hb
    · subst p
      simp only [latticeExitBarriers, latticeExitLabel, Nat.cast_zero, zero_sub, ha]
      rw [if_neg (Ne.symm (Nat.ne_of_gt hN)), neg_neg]
    · rw [hb]
      simp only [latticeExitBarriers, latticeExitLabel, if_true, Nat.cast_add, ha, hB]
      omega

/-- In the normalized mixture, the probability of a mismatch between
the reported lattice increment and the walk displacement goes to zero. -/
private theorem latticeExit_mismatch_tendsto {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (w : LatticeExitChoice ι → ℝ)
    (hz : ∀ i, w (.inl i) ≠ 0 → z i = 0)
    (hp : ∀ i j, w (.inr (i, j)) ≠ 0 → 0 < z i ∧ z j < 0) :
    Tendsto (fun k => ∑ c, w c * fairPathAverage (fun ω : Fin k → Bool =>
      let b := latticeExitBarriers z c
      let p := cappedWalkPosition b.1 k b.2 ω
      if (p : ℤ) - b.2 ≠ z (latticeExitLabel z c p) then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  classical
  let f (c : LatticeExitChoice ι) (k : ℕ) (ω : Fin k → Bool) : ℝ :=
    let b := latticeExitBarriers z c
    let p := cappedWalkPosition b.1 k b.2 ω
    if (p : ℤ) - b.2 ≠ z (latticeExitLabel z c p) then 1 else 0
  have H (c : LatticeExitChoice ι) : Tendsto (fun k => w c * fairPathAverage (f c k)) atTop (𝓝 0) := by
    by_cases hc : w c = 0
    · simpa only [hc, zero_mul] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    · have hgood (p : ℕ) (hbd : p = 0 ∨ p = (latticeExitBarriers z c).1) :
          (p : ℤ) - (latticeExitBarriers z c).2 = z (latticeExitLabel z c p) :=
        latticeExit_displacement_of_boundary z c p
          (fun i he => hz i (he ▸ hc)) (fun i j he => hp i j (he ▸ hc)) hbd
      cases c with
      | inl i =>
        have hzero (k : ℕ) (ω : Fin k → Bool) : cappedWalkPosition 0 k 0 ω = 0 := by
          cases k <;> rfl
        have he (k : ℕ) : f (.inl i) k = fun _ => 0 := by
          funext ω
          simp [f, latticeExitBarriers, latticeExitLabel, hzero, hz i hc]
        simpa only [he, fairPathAverage_const, mul_zero] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
      | inr ij =>
        rcases ij with ⟨i, j⟩
        let b := latticeExitBarriers z (.inr (i, j))
        obtain ⟨hi, hj⟩ := hp i j hc
        have hN : 0 < b.1 := by
          change 0 < (-z j).toNat + (z i).toNat
          omega
        have hstart : b.2 ≤ b.1 := by dsimp [b, latticeExitBarriers]; omega
        have Hint := cappedWalkPosition_interior_tendsto b.1 b.2 hN hstart
        have hcmp (k : ℕ) : fairPathAverage (f (.inr (i, j)) k) ≤ fairPathAverage
            (fun p : Fin k → Bool => if 0 < cappedWalkPosition b.1 k b.2 p ∧
              cappedWalkPosition b.1 k b.2 p < b.1 then (1 : ℝ) else 0) := by
          apply fairPathAverage_mono
          intro ω
          let p := cappedWalkPosition b.1 k b.2 ω
          have hp' := cappedWalkPosition_le b.1 k b.2 hstart ω
          by_cases hbd : p = 0 ∨ p = b.1
          · have e := hgood p hbd
            change (if (p : ℤ) - b.2 ≠ z (latticeExitLabel z (.inr (i, j)) p) then 1 else 0) ≤
              (if 0 < p ∧ p < b.1 then (1 : ℝ) else 0)
            rw [if_neg (fun hn => hn e)]
            split <;> norm_num
          · have ht : 0 < p ∧ p < b.1 := by dsimp [p] at hbd ⊢; omega
            change (if (p : ℤ) - b.2 ≠ z (latticeExitLabel z (.inr (i, j)) p) then 1 else 0) ≤
              (if 0 < p ∧ p < b.1 then (1 : ℝ) else 0)
            rw [if_pos ht]
            split <;> norm_num
        have hlim := squeeze_zero (fun k => by
          have H := fairPathAverage_mono (f := fun _ => (0 : ℝ)) (g := f (.inr (i, j)) k)
            (fun ω => by dsimp [f]; split <;> norm_num)
          simpa only [fairPathAverage_const] using H) hcmp Hint
        simpa only [mul_zero] using (tendsto_const_nhds (x := w (.inr (i, j)))).mul hlim
  simpa only [Finset.sum_const_zero, f] using (tendsto_finset_sum Finset.univ fun c _ => H c)

/-- One capped adaptive exit, evaluated against a function of the next
state, displacement and elapsed steps. -/
private def adaptiveExitAverage {σ ι : Type*} [Fintype ι] (k : ℕ)
    (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (j : ℕ) (x : σ) (f : σ × ℤ × ℝ → ℝ) : ℝ :=
  ∑ c, weight j x c * fairPathAverage (fun p : Fin k → Bool =>
    let b := barriers j x c
    let a := cappedWalkPosition b.1 k b.2 p
    f (update j x c a, (a : ℤ) - b.2, cappedWalkTime b.1 1 k b.2 p))

private theorem adaptiveExitAverage_state {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype ι] (k : ℕ) (weight : ℕ → σ → ι → ℝ) (barriers : ℕ → σ → ι → ℕ × ℕ)
    (update : ℕ → σ → ι → ℕ → σ) (j : ℕ) (x : σ) (f : σ → ℝ) :
    adaptiveExitAverage k weight barriers update j x (fun y => f y.1) =
      ∑ b : σ, adaptiveExitAverage k weight barriers update j x (fun y =>
        if y.1 = b then 1 else 0) * f b := by
  classical
  have he (y : σ) : (∑ b : σ, (if y = b then (1 : ℝ) else 0) * f b) = f y := by
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (by
      intro b _ hb
      simp [Ne.symm hb])]
    simp
  unfold adaptiveExitAverage
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  -- The factor from the choice can be taken outside the finite state sum.
  have H (b : σ) : (weight j x c * fairPathAverage (fun p : Fin k → Bool =>
      if update j x c (cappedWalkPosition (barriers j x c).1 k (barriers j x c).2 p) = b
        then 1 else 0)) * f b =
      weight j x c * fairPathAverage (fun p : Fin k → Bool =>
        (if update j x c (cappedWalkPosition (barriers j x c).1 k (barriers j x c).2 p) = b
          then 1 else 0) * f b) := by
    rw [mul_assoc]
    congr 1
    simpa only [mul_comm] using (fairPathAverage_mul (f b) (fun p : Fin k → Bool =>
      if update j x c (cappedWalkPosition (barriers j x c).1 k (barriers j x c).2 p) = b
        then 1 else 0)).symm
  simp only [Finset.sum_mul, H, ← Finset.mul_sum, ← fairPathAverage_sum, he]

private theorem weightedAdaptiveWalkAverage_state_succ {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype ι] (k m : ℕ) (weight : ℕ → σ → ι → ℝ)
    (barriers : ℕ → σ → ι → ℕ × ℕ) (update : ℕ → σ → ι → ℕ → σ)
    (x : σ) (f : σ → ℝ) :
    weightedAdaptiveWalkAverage k (m + 1) weight barriers update x (fun y => f y.1) =
      ∑ y : σ, adaptiveExitAverage k weight barriers update m x (fun v =>
        if v.1 = y then 1 else 0) *
        weightedAdaptiveWalkAverage k m weight barriers update y (fun v => f v.1) := by
  rw [weightedAdaptiveWalkAverage_succ]
  exact adaptiveExitAverage_state k weight barriers update m x
    (fun y => weightedAdaptiveWalkAverage k m weight barriers update y (fun v => f v.1))

private def finiteStateWalkAverage {σ : Type*} [Fintype σ]
    (P : ℕ → σ → σ → ℝ) (f : σ → ℝ) : ℕ → σ → ℝ
  | 0, x => f x
  | m + 1, x => ∑ y, P m x y * finiteStateWalkAverage P f m y

/-- Convergence of the one-step state probabilities implies convergence
of every terminal-state test after a fixed number of adaptive exits. -/
private theorem weightedAdaptiveWalkAverage_state_tendsto {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype ι] (weight : ℕ → σ → ι → ℝ)
    (barriers : ℕ → σ → ι → ℕ × ℕ) (update : ℕ → σ → ι → ℕ → σ)
    (P : ℕ → σ → σ → ℝ)
    (hP : ∀ j x y, Tendsto (fun k => adaptiveExitAverage k weight barriers update j x
      (fun v => if v.1 = y then 1 else 0)) atTop (𝓝 (P j x y)))
    (m : ℕ) (x : σ) (f : σ → ℝ) :
    Tendsto (fun k => weightedAdaptiveWalkAverage k m weight barriers update x (fun v => f v.1))
      atTop (𝓝 (finiteStateWalkAverage P f m x)) := by
  induction m generalizing x with
  | zero =>
    simpa only [weightedAdaptiveWalkAverage, weightedAdaptiveWalk, one_mul, Fintype.sum_unique,
      fairPathAverage_const, finiteStateWalkAverage] using
      (tendsto_const_nhds (x := f x) (f := (atTop : Filter ℕ)))
  | succ m ih =>
    simp only [weightedAdaptiveWalkAverage_state_succ, finiteStateWalkAverage]
    exact tendsto_finset_sum Finset.univ fun y _ => (hP m x y).mul (ih y)

/-- For a sequence of labeled lattice exit mixtures, the limiting state
process uses uniform labels at each stage. -/
private theorem latticeExitWalk_state_tendsto {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    (z : ℕ → σ → ι → ℤ) (weight : ℕ → σ → LatticeExitChoice ι → ℝ)
    (next : ℕ → σ → ι → σ) (h : ℝ)
    (hlaw : ∀ j x (f : ι → ℝ), Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun a _ => f a))
        atTop (𝓝 ((∑ a, f a) / Fintype.card ι)))
    (m : ℕ) (x : σ) (f : σ → ℝ) :
    let barriers := fun j x => latticeExitBarriers (z j x)
    let update := fun j x c p => next j x (latticeExitLabel (z j x) c p)
    let P := fun j x y => (∑ a : ι, if next j x a = y then (1 : ℝ) else 0) / Fintype.card ι
    Tendsto (fun k => weightedAdaptiveWalkAverage k m weight barriers update x (fun s => f s.1))
      atTop (𝓝 (finiteStateWalkAverage P f m x)) := by
  dsimp only
  apply weightedAdaptiveWalkAverage_state_tendsto
  intro j x y
  exact hlaw j x (fun a => if next j x a = y then 1 else 0)

private theorem colorAverage_coordinateColorMean {n c : ℕ} (hc : 0 < c)
    (v : Fin n) (f : (Fin n → Fin c) → ℝ) :
    colorAverage (coordinateColorMean v f) = colorAverage f := by
  have H := colorAverage_mul_eq_zero_of_sum_update (⟨0, hc⟩ : Fin c)
    (fun _ : Fin n → Fin c => (1 : ℝ)) (fun χ => f χ - coordinateColorMean v f χ)
    (fun _ _ _ => rfl) (sum_update_sub_coordinateColorMean hc v f)
  simp only [one_mul, colorAverage_sub] at H
  linarith

private def uniformColorUpdateKernel {n c : ℕ} (v : ℕ → Fin n) (j : ℕ)
    (x y : Fin n → Fin c) : ℝ :=
  (∑ a : Fin c, if Function.update x (v j) a = y then (1 : ℝ) else 0) / (c : ℝ)

private theorem finiteStateWalkAverage_uniformColorUpdate_succ {n c : ℕ} (v : ℕ → Fin n)
    (f : (Fin n → Fin c) → ℝ) (m : ℕ) (x : Fin n → Fin c) :
    finiteStateWalkAverage (uniformColorUpdateKernel (c := c) v) f (m + 1) x =
      (∑ a : Fin c, finiteStateWalkAverage (uniformColorUpdateKernel v) f m
        (Function.update x (v m) a)) / (c : ℝ) := by
  classical
  rw [finiteStateWalkAverage]
  unfold uniformColorUpdateKernel
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single_of_mem (Function.update x (v m) a) (Finset.mem_univ _) (by
    intro y _ hy
    simp [Ne.symm hy])]
  simp

/-- Updating distinct coordinates with independent uniform colors is
equivalent to taking those coordinates from one uniform coloring. -/
private theorem finiteStateWalkAverage_uniformColorUpdate_mask {n c : ℕ} (hc : 0 < c)
    (v : ℕ → Fin n) (m : ℕ)
    (hinj : ∀ i j, i < m → j < m → v i = v j → i = j)
    (f : (Fin n → Fin c) → ℝ) (x : Fin n → Fin c) :
    finiteStateWalkAverage (uniformColorUpdateKernel v) f m x =
      colorAverage (fun χ => f (fun u => if ∃ j < m, v j = u then χ u else x u)) := by
  classical
  induction m generalizing x with
  | zero =>
    simp only [finiteStateWalkAverage, Nat.not_lt_zero, false_and, exists_false, if_false]
    exact (colorAverage_const hc _).symm
  | succ m ih =>
    rw [finiteStateWalkAverage_uniformColorUpdate_succ]
    have hprev : ∀ i j, i < m → j < m → v i = v j → i = j :=
      fun i j hi hj he => hinj i j (by omega) (by omega) he
    let g (χ : Fin n → Fin c) :=
      f (fun u => if ∃ j < m + 1, v j = u then χ u else x u)
    have hmask (a : Fin c) (χ : Fin n → Fin c) :
        g (Function.update χ (v m) a) =
          f (fun u => if ∃ j < m, v j = u then χ u else Function.update x (v m) a u) := by
      dsimp only [g]
      apply congrArg f
      funext u
      by_cases hu : u = v m
      · subst u
        have hm : ∃ j < m + 1, v j = v m := ⟨m, by omega, rfl⟩
        have hn : ¬ ∃ j < m, v j = v m := by
          rintro ⟨j, hj, he⟩
          have := hinj j m (by omega) (by omega) he
          omega
        simp [hm, hn]
      · have he : (∃ j < m + 1, v j = u) ↔ ∃ j < m, v j = u := by
          constructor
          · rintro ⟨j, hj, hju⟩
            have hj' : j ≠ m := fun h => hu (h ▸ hju.symm)
            exact ⟨j, by omega, hju⟩
          · rintro ⟨j, hj, he⟩
            exact ⟨j, by omega, he⟩
        simp only [he, Function.update_of_ne hu]
    have hi (a : Fin c) : finiteStateWalkAverage (uniformColorUpdateKernel v) f m
          (Function.update x (v m) a) =
        colorAverage (fun χ => g (Function.update χ (v m) a)) := by
      rw [ih hprev, show (fun χ => g (Function.update χ (v m) a)) =
        (fun χ => f (fun u => if ∃ j < m, v j = u then χ u else Function.update x (v m) a u)) from
        funext (hmask a)]
    simp_rw [hi]
    rw [← colorAverage_sum]
    change colorAverage (fun χ => ∑ a : Fin c, g (Function.update χ (v m) a)) / (c : ℝ) = colorAverage g
    rw [div_eq_mul_inv, ← colorAverage_mul_const]
    simpa only [coordinateColorMean, div_eq_mul_inv] using colorAverage_coordinateColorMean hc (v m) g

/-- The adaptive process exposes vertices in increasing order. The
recursion index counts the vertices still to be exposed after this one. -/
private def exposureVertex (n : ℕ) (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨n - 1 - j, by omega⟩

private theorem exposureVertex_injective_below (n : ℕ) (hn : 0 < n)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : exposureVertex n hn i = exposureVertex n hn j) : i = j := by
  have H := congrArg Fin.val h
  change n - 1 - i = n - 1 - j at H
  omega

private theorem finiteStateWalkAverage_exposure_uniform {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (x : Fin n → Fin c) (f : (Fin n → Fin c) → ℝ) :
    finiteStateWalkAverage (uniformColorUpdateKernel (exposureVertex n hn)) f n x = colorAverage f := by
  rw [finiteStateWalkAverage_uniformColorUpdate_mask hc _ n
    (fun _ _ hi hj he => exposureVertex_injective_below n hn hi hj he)]
  have hcover (u : Fin n) : ∃ j < n, exposureVertex n hn j = u := by
    refine ⟨n - 1 - u.val, by omega, Fin.ext ?_⟩
    change n - 1 - (n - 1 - u.val) = u.val
    have hu := u.isLt
    omega
  simp only [hcover, if_true]

/-- The terminal coloring of the lattice exit process converges to the
uniform coloring law. -/
private theorem exposureLatticeWalk_state_tendsto {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (z : ℕ → (Fin n → Fin c) → Fin c → ℤ)
    (weight : ℕ → (Fin n → Fin c) → LatticeExitChoice (Fin c) → ℝ) (h : ℝ)
    (hlaw : ∀ j x (f : Fin c → ℝ), Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun a _ => f a))
        atTop (𝓝 ((∑ a, f a) / (c : ℝ))))
    (x : Fin n → Fin c) (f : (Fin n → Fin c) → ℝ) :
    let barriers := fun j x => latticeExitBarriers (z j x)
    let update := fun j x c p =>
      Function.update x (exposureVertex n hn j) (latticeExitLabel (z j x) c p)
    Tendsto (fun k => weightedAdaptiveWalkAverage k n weight barriers update x (fun s => f s.1))
      atTop (𝓝 (colorAverage f)) := by
  classical
  have H := latticeExitWalk_state_tendsto z weight
    (fun j x a => Function.update x (exposureVertex n hn j) a) h
    (fun j x g => by simpa only [Fintype.card_fin] using hlaw j x g) n x f
  have he : (fun j (x y : Fin n → Fin c) => (∑ a : Fin c,
        if Function.update x (exposureVertex n hn j) a = y then (1 : ℝ) else 0) /
        (Fintype.card (Fin c) : ℝ)) = uniformColorUpdateKernel (exposureVertex n hn) := by
    funext j x y
    simp only [Fintype.card_fin, uniformColorUpdateKernel]
  dsimp only at H ⊢
  rw [he, finiteStateWalkAverage_exposure_uniform hn hc] at H
  exact H

private theorem adaptiveExitAverage_mono {σ ι : Type*} [Fintype ι] (k : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (m : ℕ) (x : σ) (hw : ∀ c, 0 ≤ w m x c) (f g : σ × ℤ × ℝ → ℝ)
    (hfg : ∀ c (p : Fin k → Bool),
      let a := cappedWalkPosition (b m x c).1 k (b m x c).2 p
      let s := (u m x c a, (a : ℤ) - (b m x c).2, cappedWalkTime (b m x c).1 1 k (b m x c).2 p)
      f s ≤ g s) :
    adaptiveExitAverage k w b u m x f ≤ adaptiveExitAverage k w b u m x g :=
  Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (fairPathAverage_mono (hfg c)) (hw c)

private theorem adaptiveExitAverage_add {σ ι : Type*} [Fintype ι] (k : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (m : ℕ) (x : σ) (f g : σ × ℤ × ℝ → ℝ) :
    adaptiveExitAverage k w b u m x (fun s => f s + g s) =
      adaptiveExitAverage k w b u m x f + adaptiveExitAverage k w b u m x g := by
  simp only [adaptiveExitAverage, fairPathAverage_add, mul_add, Finset.sum_add_distrib]

private theorem adaptiveExitAverage_const_mul {σ ι : Type*} [Fintype ι] (k : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (m : ℕ) (x : σ) (a : ℝ) (f : σ × ℤ × ℝ → ℝ) :
    adaptiveExitAverage k w b u m x (fun s => a * f s) =
      a * adaptiveExitAverage k w b u m x f := by
  simp only [adaptiveExitAverage, fairPathAverage_mul, mul_left_comm _ a, ← Finset.mul_sum]

private theorem adaptiveExitAverage_const {σ ι : Type*} [Fintype ι] (k : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (m : ℕ) (x : σ) (hw : ∑ c, w m x c = 1) (a : ℝ) :
    adaptiveExitAverage k w b u m x (fun _ => a) = a := by
  simp only [adaptiveExitAverage, fairPathAverage_const, ← Finset.sum_mul, hw, one_mul]

private theorem weightedAdaptiveWalkAverage_add {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (x : σ) (f g : σ × ℤ × ℝ → ℝ) :
    weightedAdaptiveWalkAverage k m w b u x (fun s => f s + g s) =
      weightedAdaptiveWalkAverage k m w b u x f + weightedAdaptiveWalkAverage k m w b u x g := by
  simp only [weightedAdaptiveWalkAverage, mul_add, Finset.sum_add_distrib, fairPathAverage_add]

private theorem weightedAdaptiveWalkAverage_const {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (x : σ) (hw : ∀ j x, ∑ c, w j x c = 1) (a : ℝ) :
    weightedAdaptiveWalkAverage k m w b u x (fun _ => a) = a := by
  simp only [weightedAdaptiveWalkAverage, ← Finset.sum_mul,
    weightedAdaptiveWalk_weight_sum k m w b u hw, one_mul, fairPathAverage_const]

private theorem weightedAdaptiveWalkAverage_succ_exit {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (x : σ) (f : σ × ℤ × ℝ → ℝ) :
    weightedAdaptiveWalkAverage k (m + 1) w b u x f =
      adaptiveExitAverage k w b u m x (fun p =>
        weightedAdaptiveWalkAverage k m w b u p.1 (fun q =>
          f (q.1, p.2.1 + q.2.1, p.2.2 + q.2.2))) :=
  weightedAdaptiveWalkAverage_succ k m w b u x f

/-- Conditional centering makes elapsed-time errors add in squared mean.
The state potentials record the accumulated conditional means and a
bound for the accumulated conditional second moments. -/
private theorem weightedAdaptiveWalk_timing_residual_sq_le {σ ι : Type*} [Fintype ι]
    (k m : ℕ) (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ)
    (u : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x c, 0 ≤ w j x c)
    (hn : ∀ j x, ∑ c, w j x c = 1) (scale : ℝ)
    (Q V μ ν : ℕ → σ → ℝ)
    (hQ : ∀ j < m, ∀ x c i, Q j (u j x c i) - Q (j + 1) x = μ j x)
    (hV : ∀ j < m, ∀ x c i, V j (u j x c i) - V (j + 1) x = ν j x)
    (hμ : ∀ j < m, ∀ x, adaptiveExitAverage k w b u j x (fun s => scale * s.2.2) = μ j x)
    (hν : ∀ j < m, ∀ x, adaptiveExitAverage k w b u j x (fun s => (scale * s.2.2) ^ 2) ≤ ν j x)
    (x : σ) (a : ℝ) :
    weightedAdaptiveWalkAverage k m w b u x
      (fun s => (a + scale * s.2.2 - (Q 0 s.1 - Q m x)) ^ 2) ≤
    a ^ 2 + weightedAdaptiveWalkAverage k m w b u x (fun s => V 0 s.1 - V m x) := by
  classical
  induction m generalizing x a with
  | zero => simp [weightedAdaptiveWalkAverage, weightedAdaptiveWalk, fairPathAverage_const]
  | succ m ih =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    let E := adaptiveExitAverage k w b u m x
    let W := weightedAdaptiveWalkAverage k m w b u
    let F (s : σ × ℤ × ℝ) := W s.1 (fun t => V 0 t.1 - V m s.1)
    have hsecond : E (fun s => (a + scale * s.2.2 - μ m x) ^ 2) ≤ a ^ 2 + ν m x := by
      have he (s : σ × ℤ × ℝ) : (a + scale * s.2.2 - μ m x) ^ 2 =
          ((scale * s.2.2) ^ 2 + (2 * (a - μ m x)) * (scale * s.2.2)) + (a - μ m x) ^ 2 := by ring
      simp only [he, E, adaptiveExitAverage_add, adaptiveExitAverage_const_mul,
        adaptiveExitAverage_const k w b u m x (hn m x), hμ m hm]
      nlinarith only [hν m hm x, sq_nonneg (μ m x)]
    have hleft :
        weightedAdaptiveWalkAverage k (m + 1) w b u x
          (fun s => (a + scale * s.2.2 - (Q 0 s.1 - Q (m + 1) x)) ^ 2) ≤
          E (fun s => (a + scale * s.2.2 - μ m x) ^ 2 + F s) := by
      rw [weightedAdaptiveWalkAverage_succ_exit]
      apply adaptiveExitAverage_mono _ _ _ _ _ _ (hw m x)
      intro c p
      let i := cappedWalkPosition (b m x c).1 k (b m x c).2 p
      let t := cappedWalkTime (b m x c).1 1 k (b m x c).2 p
      let y := u m x c i
      have H := ih (fun j hj => hQ j (hj.trans hm)) (fun j hj => hV j (hj.trans hm))
        (fun j hj => hμ j (hj.trans hm)) (fun j hj => hν j (hj.trans hm)) y
        (a + scale * t - μ m x)
      have he (s : σ × ℤ × ℝ) :
          a + scale * (t + s.2.2) - (Q 0 s.1 - Q (m + 1) x) =
            a + scale * t - μ m x + scale * s.2.2 - (Q 0 s.1 - Q m y) := by
        have HQ : Q m y - Q (m + 1) x = μ m x := hQ m hm x c i
        linarith
      change W y (fun s => (a + scale * (t + s.2.2) - (Q 0 s.1 - Q (m + 1) x)) ^ 2) ≤
        (a + scale * t - μ m x) ^ 2 + W y (fun s => V 0 s.1 - V m y)
      simpa only [he] using H
    have hright :
        weightedAdaptiveWalkAverage k (m + 1) w b u x (fun s => V 0 s.1 - V (m + 1) x) =
          E F + ν m x := by
      rw [weightedAdaptiveWalkAverage_succ_exit, ← adaptiveExitAverage_const k w b u m x (hn m x) (ν m x),
        ← adaptiveExitAverage_add]
      unfold adaptiveExitAverage
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      apply congrArg fairPathAverage
      funext p
      let i := cappedWalkPosition (b m x c).1 k (b m x c).2 p
      let y := u m x c i
      have he (s : σ × ℤ × ℝ) : V 0 s.1 - V (m + 1) x = (V 0 s.1 - V m y) + ν m x := by
        have HV : V m y - V (m + 1) x = ν m x := hV m hm x c i
        linarith
      change W y (fun s => V 0 s.1 - V (m + 1) x) = W y (fun s => V 0 s.1 - V m y) + ν m x
      simp only [he, W, weightedAdaptiveWalkAverage_add, weightedAdaptiveWalkAverage_const _ _ _ _ _ _ hn]
    apply hleft.trans
    rw [hright]
    change adaptiveExitAverage k w b u m x (fun s => (a + scale * s.2.2 - μ m x) ^ 2 + F s) ≤ _
    rw [adaptiveExitAverage_add]
    change E (fun s => (a + scale * s.2.2 - μ m x) ^ 2) + E F ≤ _
    linarith

private theorem weightedAdaptiveWalkAverage_mono {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (x : σ) (hw : ∀ j x c, 0 ≤ w j x c)
    (f g : σ × ℤ × ℝ → ℝ) (hfg : ∀ s, f s ≤ g s) :
    weightedAdaptiveWalkAverage k m w b u x f ≤ weightedAdaptiveWalkAverage k m w b u x g :=
  fairPathAverage_mono fun ω => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hfg _) (weightedAdaptiveWalk_weight_nonneg k m w b u hw x c ω)

private theorem weightedAdaptiveWalkAverage_const_mul {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (x : σ) (a : ℝ) (f : σ × ℤ × ℝ → ℝ) :
    weightedAdaptiveWalkAverage k m w b u x (fun s => a * f s) =
      a * weightedAdaptiveWalkAverage k m w b u x f := by
  simp only [weightedAdaptiveWalkAverage, mul_left_comm _ a, ← Finset.mul_sum, fairPathAverage_mul]

/-- The total timing error is controlled by the centered residual and the
terminal conditional-mean error. -/
private theorem weightedAdaptiveWalk_timing_error_of_residual {σ ι : Type*} [Fintype ι]
    (k m : ℕ) (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ)
    (u : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x c, 0 ≤ w j x c) (scale M : ℝ)
    (Q : σ → ℝ) (x : σ)
    (hres : weightedAdaptiveWalkAverage k m w b u x (fun s => (scale * s.2.2 - Q s.1) ^ 2) ≤ M) :
    weightedAdaptiveWalkAverage k m w b u x (fun s => (scale * s.2.2 - 1) ^ 2) ≤
      2 * (M + weightedAdaptiveWalkAverage k m w b u x (fun s => (Q s.1 - 1) ^ 2)) := by
  have H := weightedAdaptiveWalkAverage_mono k m w b u x hw
    (fun s => (scale * s.2.2 - 1) ^ 2)
    (fun s => 2 * ((scale * s.2.2 - Q s.1) ^ 2 + (Q s.1 - 1) ^ 2))
    (fun s => by dsimp only; nlinarith [sq_nonneg ((scale * s.2.2 - Q s.1) - (Q s.1 - 1))])
  rw [weightedAdaptiveWalkAverage_const_mul, weightedAdaptiveWalkAverage_add] at H
  linarith

private theorem weightedAdaptiveWalkAverage_terminal_sum {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype ι] (k m : ℕ) (w : ℕ → σ → ι → ℝ)
    (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ) (x : σ) (f : σ → ℝ) :
    weightedAdaptiveWalkAverage k m w b u x (fun s => f s.1) =
      ∑ y, weightedAdaptiveWalkAverage k m w b u x (fun s => if s.1 = y then 1 else 0) * f y := by
  classical
  have he (z : σ) : (∑ y : σ, (if z = y then (1 : ℝ) else 0) * f y) = f z := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (by
      intro y _ hy
      simp [Ne.symm hy])]
    simp
  have hs (g : σ → σ × ℤ × ℝ → ℝ) :
      weightedAdaptiveWalkAverage k m w b u x (fun s => ∑ y, g y s) =
        ∑ y, weightedAdaptiveWalkAverage k m w b u x (g y) := by
    let A (ω : Fin (exitWalkBudget k m) → Bool) (c : Fin m → ι) :=
      weightedAdaptiveWalk k w b u m x c ω
    have H (ω : Fin (exitWalkBudget k m) → Bool) :
        (∑ c, (A ω c).2 * ∑ y, g y (A ω c).1) = ∑ y, ∑ c, (A ω c).2 * g y (A ω c).1 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    change fairPathAverage (fun ω => ∑ c, (A ω c).2 * ∑ y, g y (A ω c).1) = _
    simp only [H, fairPathAverage_sum, A, weightedAdaptiveWalkAverage]
  calc
    _ = weightedAdaptiveWalkAverage k m w b u x
          (fun s => ∑ y, (if s.1 = y then (1 : ℝ) else 0) * f y) := by simp only [he]
    _ = _ := hs _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simpa only [mul_comm] using weightedAdaptiveWalkAverage_const_mul k m w b u x (f y)
        (fun s => if s.1 = y then 1 else 0)

private theorem exposureLatticeWalk_varying_state_tendsto {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (z : ℕ → (Fin n → Fin c) → Fin c → ℤ)
    (weight : ℕ → (Fin n → Fin c) → LatticeExitChoice (Fin c) → ℝ) (h : ℝ)
    (hlaw : ∀ j x (f : Fin c → ℝ), Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun a _ => f a))
        atTop (𝓝 ((∑ a, f a) / (c : ℝ))))
    (x : Fin n → Fin c) (F : ℕ → (Fin n → Fin c) → ℝ) (f : (Fin n → Fin c) → ℝ)
    (hF : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (f y))) :
    let barriers := fun j x => latticeExitBarriers (z j x)
    let update := fun j x c p =>
      Function.update x (exposureVertex n hn j) (latticeExitLabel (z j x) c p)
    Tendsto (fun k => weightedAdaptiveWalkAverage k n weight barriers update x (fun s => F k s.1))
      atTop (𝓝 (colorAverage f)) := by
  classical
  dsimp only
  simp only [weightedAdaptiveWalkAverage_terminal_sum]
  have H := tendsto_finset_sum (Finset.univ : Finset (Fin n → Fin c)) fun y _ =>
    (exposureLatticeWalk_state_tendsto hn hc z weight h hlaw x (fun s => if s = y then 1 else 0)).mul
      (hF y)
  convert H using 2
  have he (s : Fin n → Fin c) :
      (∑ y : Fin n → Fin c, (if s = y then (1 : ℝ) else 0) * f y) = f s := by
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (by
      intro y _ hy
      simp [Ne.symm hy])]
    simp
  conv_lhs =>
    arg 1
    ext s
    rw [← he s]
  simp only [colorAverage_sum, colorAverage_mul_const]

private theorem exposureVertex_lt_of_gt {n : ℕ} (hn : 0 < n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i < j) :
    exposureVertex n hn j < exposureVertex n hn i := by
  change n - 1 - j < n - 1 - i
  omega

private theorem exposure_remaining_sum_update {n c : ℕ} (hn : 0 < n)
    (F : ℕ → (Fin n → Fin c) → ℝ)
    (hF : ∀ j < n, ∀ x y, (∀ v < exposureVertex n hn j, x v = y v) → F j x = F j y)
    (j : ℕ) (hj : j < n) (x : Fin n → Fin c) (a : Fin c) :
    (∑ i ∈ Finset.Ico j n, F i (Function.update x (exposureVertex n hn j) a)) -
      (∑ i ∈ Finset.Ico (j + 1) n, F i x) = F j x := by
  have he (i : ℕ) (hi : i ∈ Finset.Ico j n) :
      F i (Function.update x (exposureVertex n hn j) a) = F i x := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    apply hF i hi₂
    intro v hv
    apply Function.update_of_ne
    by_cases hej : i = j
    · subst i
      exact ne_of_lt hv
    · exact ne_of_lt (hv.trans (exposureVertex_lt_of_gt hn hj hi₂ (by omega)))
  rw [Finset.sum_congr rfl he, Finset.sum_eq_sum_Ico_succ_bot hj]
  ring

/-- For the exposed coloring, the mean squared timing error is eventually
bounded by the limiting local second moments and the squared error of the
limiting predictable variation. -/
private theorem exposureLatticeWalk_timing_eventually_le {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (z : ℕ → (Fin n → Fin c) → Fin c → ℤ)
    (weight : ℕ → (Fin n → Fin c) → LatticeExitChoice (Fin c) → ℝ)
    (hw : ∀ j x a, 0 ≤ weight j x a) (hprob : ∀ j x, ∑ a, weight j x a = 1)
    (hprefix : ∀ j < n, ∀ x y, (∀ v < exposureVertex n hn j, x v = y v) →
      z j x = z j y ∧ weight j x = weight j y)
    (h : ℝ)
    (hlaw : ∀ j x (f : Fin c → ℝ), Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun a _ => f a))
        atTop (𝓝 ((∑ a, f a) / (c : ℝ))))
    (μ ν : ℕ → (Fin n → Fin c) → ℝ)
    (hμ : ∀ j < n, ∀ x, Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun _ t => t)) atTop (𝓝 (μ j x)))
    (hν : ∀ j < n, ∀ x, Tendsto (fun k =>
      latticeExitAverage (z j x) (weight j x) h k (fun _ t => t ^ 2)) atTop (𝓝 (ν j x)))
    (x : Fin n → Fin c) (M : ℝ)
    (hM : 2 * colorAverage (fun χ =>
      (∑ j ∈ Finset.range n, ν j χ) + ((∑ j ∈ Finset.range n, μ j χ) - 1) ^ 2) < M) :
    let b := fun j y => latticeExitBarriers (z j y)
    let u := fun j y a p =>
      Function.update y (exposureVertex n hn j) (latticeExitLabel (z j y) a p)
    ∀ᶠ k : ℕ in atTop,
      weightedAdaptiveWalkAverage k n weight b u x (fun s => (h ^ 2 * s.2.2 - 1) ^ 2) ≤ M := by
  classical
  let b := fun j y => latticeExitBarriers (z j y)
  let u := fun j y a p =>
    Function.update y (exposureVertex n hn j) (latticeExitLabel (z j y) a p)
  let μk k j y := latticeExitAverage (z j y) (weight j y) h k (fun _ t => t)
  let νk k j y := latticeExitAverage (z j y) (weight j y) h k (fun _ t => t ^ 2)
  let Q k m y := ∑ j ∈ Finset.Ico m n, μk k j y
  let V k m y := ∑ j ∈ Finset.Ico m n, νk k j y
  have hscale (k j : ℕ) (y : Fin n → Fin c) (g : ℝ → ℝ) :
      adaptiveExitAverage k weight b u j y (fun s => g (h ^ 2 * s.2.2)) =
        latticeExitAverage (z j y) (weight j y) h k (fun _ t => g t) := by
    simp only [adaptiveExitAverage, latticeExitAverage, cappedWalkTime_scale _ _ _ h, b]
  have hbound (k : ℕ) : weightedAdaptiveWalkAverage k n weight b u x
      (fun s => (h ^ 2 * s.2.2 - 1) ^ 2) ≤
        2 * weightedAdaptiveWalkAverage k n weight b u x
          (fun s => V k 0 s.1 + (Q k 0 s.1 - 1) ^ 2) := by
    have hQ (j : ℕ) (hj : j < n) (y : Fin n → Fin c) (a : LatticeExitChoice (Fin c)) (p : ℕ) :
        Q k j (u j y a p) - Q k (j + 1) y = μk k j y := by
      refine exposure_remaining_sum_update hn (μk k) ?_ j hj y _
      intro i hi y y' hy
      obtain ⟨hz, hw⟩ := hprefix i hi y y' hy
      simp only [μk, hz, hw]
    have hV (j : ℕ) (hj : j < n) (y : Fin n → Fin c) (a : LatticeExitChoice (Fin c)) (p : ℕ) :
        V k j (u j y a p) - V k (j + 1) y = νk k j y := by
      refine exposure_remaining_sum_update hn (νk k) ?_ j hj y _
      intro i hi y y' hy
      obtain ⟨hz, hw⟩ := hprefix i hi y y' hy
      simp only [νk, hz, hw]
    have H := weightedAdaptiveWalk_timing_residual_sq_le k n weight b u hw hprob (h ^ 2)
      (Q k) (V k) (μk k) (νk k) hQ hV
      (fun j _ y => hscale k j y id)
      (fun j _ y => (hscale k j y fun t => t ^ 2).le) x 0
    have H' : weightedAdaptiveWalkAverage k n weight b u x
        (fun s => (h ^ 2 * s.2.2 - Q k 0 s.1) ^ 2) ≤
        weightedAdaptiveWalkAverage k n weight b u x (fun s => V k 0 s.1) := by
      simpa only [Q, V, Finset.Ico_self, Finset.sum_empty, zero_add, sub_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using H
    rw [weightedAdaptiveWalkAverage_add]
    exact weightedAdaptiveWalk_timing_error_of_residual k n weight b u hw (h ^ 2) _ (Q k 0) x H'
  have hlim := exposureLatticeWalk_varying_state_tendsto hn hc z weight h hlaw x
    (fun k y => V k 0 y + (Q k 0 y - 1) ^ 2)
    (fun y => (∑ j ∈ Finset.range n, ν j y) + ((∑ j ∈ Finset.range n, μ j y) - 1) ^ 2)
    (fun y => by
      simp only [Q, V, Nat.Ico_zero_eq_range]
      exact (tendsto_finset_sum (Finset.range n) fun j hj => hν j (Finset.mem_range.mp hj) y).add
        (((tendsto_finset_sum (Finset.range n) fun j hj => hμ j (Finset.mem_range.mp hj) y).sub_const 1).pow 2))
  have H := (tendsto_const_nhds (x := (2 : ℝ))).mul hlim
  have Hem := H.eventually (eventually_lt_nhds hM)
  change ∀ᶠ k : ℕ in atTop,
    weightedAdaptiveWalkAverage k n weight b u x (fun s => (h ^ 2 * s.2.2 - 1) ^ 2) ≤ M
  filter_upwards [Hem] with k hk
  exact (hbound k).trans hk.le

private structure GraphLatticeExitData {r n c : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin n)) (hn : 0 < n) (h : ℝ) where
  z : ℕ → (Fin n → Fin c) → Fin c → ℤ
  weight : ℕ → (Fin n → Fin c) → LatticeExitChoice (Fin c) → ℝ
  secondTime : ℕ → (Fin n → Fin c) → ℝ
  representation : ∀ j χ a,
    vertexIncrement H G (exposureVertex n hn j) (Function.update χ (exposureVertex n hn j) a) =
      (z j χ a : ℝ) * h
  prefix_eq : ∀ j χ ψ, (∀ v < exposureVertex n hn j, χ v = ψ v) →
    z j χ = z j ψ ∧ weight j χ = weight j ψ
  weight_nonneg : ∀ j χ a, 0 ≤ weight j χ a
  weight_sum : ∀ j χ, ∑ a, weight j χ a = 1
  zero_choice : ∀ j χ i, weight j χ (.inl i) ≠ 0 → z j χ i = 0
  pair_choice : ∀ j χ i l, weight j χ (.inr (i, l)) ≠ 0 → 0 < z j χ i ∧ z j χ l < 0
  label_limit : ∀ j χ (f : Fin c → ℝ), Tendsto (fun k =>
    latticeExitAverage (z j χ) (weight j χ) h k (fun a _ => f a))
      atTop (𝓝 ((∑ a, f a) / (c : ℝ)))
  mean_limit : ∀ j χ, Tendsto (fun k =>
    latticeExitAverage (z j χ) (weight j χ) h k (fun _ t => t)) atTop
      (𝓝 (coordinateColorMean (exposureVertex n hn j)
        (fun ψ => vertexIncrement H G (exposureVertex n hn j) ψ ^ 2) χ))
  second_limit : ∀ j χ, Tendsto (fun k =>
    latticeExitAverage (z j χ) (weight j χ) h k (fun _ t => t ^ 2))
      atTop (𝓝 (secondTime j χ))
  second_le : ∀ j χ, secondTime j χ ≤
    (5 / 3 : ℝ) * coordinateColorMean (exposureVertex n hn j)
      (fun ψ => vertexIncrement H G (exposureVertex n hn j) ψ ^ 4) χ

private theorem graphLatticeExitData_of_lattice {r n c : ℕ} (hc : 0 < c) (hn : 0 < n)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (h : ℝ) (hh : 0 < h)
    (z : Fin n → (Fin n → Fin c) → Fin c → ℤ)
    (hz : ∀ v χ a, vertexIncrement H G v (Function.update χ v a) = (z v χ a : ℝ) * h)
    (hp : ∀ v χ ψ, (∀ u < v, χ u = ψ u) → ∀ a, z v χ a = z v ψ a)
    (hs : ∀ v χ, ∑ a, z v χ a = 0) :
    Nonempty (GraphLatticeExitData (c := c) H G hn h) := by
  classical
  letI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  let canon (j : ℕ) (χ : Fin n → Fin c) (v : Fin n) : Fin c :=
    if v < exposureVertex n hn j then χ v else ⟨0, hc⟩
  have hcanon (j : ℕ) (χ ψ : Fin n → Fin c)
      (he : ∀ v < exposureVertex n hn j, χ v = ψ v) : canon j χ = canon j ψ := by
    funext v
    by_cases hv : v < exposureVertex n hn j
    · simp [canon, hv, he v hv]
    · simp [canon, hv]
  have Hlaw (v : Fin n) (χ : Fin n → Fin c) :=
    latticeExitAverage_limits (z v χ) h hh (by
      rw [← Finset.sum_mul, ← Int.cast_sum, hs, Int.cast_zero, zero_mul])
  choose w hw hnorm hzero hpair hlaw htime q hq htime₂ using Hlaw
  let z' j χ := z (exposureVertex n hn j) (canon j χ)
  have hrepr (j : ℕ) (χ : Fin n → Fin c) (a : Fin c) :
      vertexIncrement H G (exposureVertex n hn j) (Function.update χ (exposureVertex n hn j) a) =
        (z' j χ a : ℝ) * h := by
    rw [hz, hp (exposureVertex n hn j) χ (canon j χ) (fun v hv => by simp [canon, hv])]
  refine ⟨{
    z := z'
    weight := fun j χ => w (exposureVertex n hn j) (canon j χ)
    secondTime := fun j χ => q (exposureVertex n hn j) (canon j χ)
    representation := hrepr
    prefix_eq := fun j χ ψ he => by simp only [z', hcanon j χ ψ he, and_self]
    weight_nonneg := fun j χ => hw _ _
    weight_sum := fun j χ => hnorm _ _
    zero_choice := fun j χ => hzero _ _
    pair_choice := fun j χ => hpair _ _
    label_limit := fun j χ f => by simpa only [Fintype.card_fin] using hlaw (exposureVertex n hn j) (canon j χ) f
    mean_limit := ?_
    second_limit := fun j χ => htime₂ _ _
    second_le := ?_
  }⟩
  · intro j χ
    simp only [coordinateColorMean, hrepr, z']
    simpa only [Fintype.card_fin] using
      htime (exposureVertex n hn j) (canon j χ)
  · intro j χ
    simp only [coordinateColorMean, hrepr, z']
    simpa only [Fintype.card_fin] using
      hq (exposureVertex n hn j) (canon j χ)

private theorem sum_exposureVertex {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (∑ j ∈ Finset.range n, f (exposureVertex n hn j)) = ∑ v : Fin n, f v := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun j => exposureVertex n hn j) (by
    apply Finite.injective_iff_bijective.mp
    intro i j he
    apply Fin.ext
    exact exposureVertex_injective_below n hn i.isLt j.isLt he)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem graphLatticeExitData_timing {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty)
    (hn : 0 < n) (h : ℝ) (D : GraphLatticeExitData (c := c) H G hn h)
    (x : Fin n → Fin c) (M : ℝ)
    (hM : 8 * (martingaleFourthSum c H G + martingaleQuadraticVariance c H G) < M) :
    let b := fun j y => latticeExitBarriers (D.z j y)
    let u := fun j y a p =>
      Function.update y (exposureVertex n hn j) (latticeExitLabel (D.z j y) a p)
    ∀ᶠ k : ℕ in atTop,
      weightedAdaptiveWalkAverage k n D.weight b u x (fun s => (h ^ 2 * s.2.2 - 1) ^ 2) ≤ M := by
  let μ (j : ℕ) (χ : Fin n → Fin c) := coordinateColorMean (exposureVertex n hn j)
    (fun ψ => vertexIncrement H G (exposureVertex n hn j) ψ ^ 2) χ
  have hμ (χ : Fin n → Fin c) : (∑ j ∈ Finset.range n, μ j χ) = predictableQuadraticVariation c H G χ :=
    sum_exposureVertex hn (fun v => coordinateColorMean v
      (fun ψ => vertexIncrement H G v ψ ^ 2) χ)
  have hν : colorAverage (fun χ => ∑ j ∈ Finset.range n, D.secondTime j χ) ≤
      (5 / 3 : ℝ) * martingaleFourthSum c H G := by
    have Hν (χ : Fin n → Fin c) :
        0 ≤ (5 / 3 : ℝ) * (∑ v : Fin n, coordinateColorMean v
          (fun ψ => vertexIncrement H G v ψ ^ 4) χ) -
            ∑ j ∈ Finset.range n, D.secondTime j χ := by
      rw [← sum_exposureVertex hn, Finset.mul_sum, sub_nonneg]
      exact Finset.sum_le_sum fun j _ => D.second_le j χ
    have Havg := colorAverage_nonneg _ Hν
    simp only [colorAverage_sub, colorAverage_const_mul, colorAverage_sum,
      colorAverage_coordinateColorMean (by omega : 0 < c)] at Havg
    simpa only [colorAverage_sum, martingaleFourthSum] using sub_nonneg.mp Havg
  apply exposureLatticeWalk_timing_eventually_le hn (by omega) D.z D.weight D.weight_nonneg
    D.weight_sum (fun j _ => D.prefix_eq j) h D.label_limit μ D.secondTime
    (fun j _ => D.mean_limit j) (fun j _ => D.second_limit j) x M
  simp only [colorAverage_add, hμ]
  have hp := predictableQuadraticVariation_error hr hc H G hCopies
  linarith [martingaleFourthSum_nonneg c H G, martingaleQuadraticVariance_nonneg c H G]

private theorem graphLatticeExitData_mesh {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty)
    (hn : 0 < n) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ m : ℕ,
      Nonempty (GraphLatticeExitData (c := c) H G hn (h₀ / ((m : ℝ) + 1))) := by
  obtain ⟨h₀, hh₀, Hlat⟩ := conditionalVertexIncrement_lattice hr hc H G hCopies
  refine ⟨h₀, hh₀, fun m => ?_⟩
  obtain ⟨z, hz, hp, hs⟩ := Hlat m
  exact graphLatticeExitData_of_lattice (by omega) hn H G _ (by positivity) z hz hp hs

/-- A union bound along the adaptive exits, expressed using the accumulated
increment potential of the current state. -/
private theorem weightedAdaptiveWalk_displacement_mismatch_le {σ ι : Type*} [Fintype ι]
    (k m : ℕ) (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ)
    (u : ℕ → σ → ι → ℕ → σ) (hw : ∀ j x c, 0 ≤ w j x c)
    (hn : ∀ j x, ∑ c, w j x c = 1) (h e : ℝ)
    (S : ℕ → σ → ℝ)
    (hlocal : ∀ j < m, ∀ x, adaptiveExitAverage k w b u j x (fun s =>
      if h * (s.2.1 : ℝ) ≠ S j s.1 - S (j + 1) x then (1 : ℝ) else 0) ≤ e)
    (x : σ) :
    weightedAdaptiveWalkAverage k m w b u x (fun s =>
      if h * (s.2.1 : ℝ) ≠ S 0 s.1 - S m x then (1 : ℝ) else 0) ≤ (m : ℝ) * e := by
  classical
  induction m generalizing x with
  | zero => simp [weightedAdaptiveWalkAverage, weightedAdaptiveWalk, fairPathAverage_const]
  | succ m ih =>
    rw [weightedAdaptiveWalkAverage_succ_exit]
    let E := adaptiveExitAverage k w b u m x
    let I (p : σ × ℤ × ℝ) : ℝ :=
      if h * (p.2.1 : ℝ) ≠ S m p.1 - S (m + 1) x then 1 else 0
    have H : E (fun p => weightedAdaptiveWalkAverage k m w b u p.1 (fun q =>
        if h * ((p.2.1 + q.2.1 : ℤ) : ℝ) ≠ S 0 q.1 - S (m + 1) x then (1 : ℝ) else 0)) ≤
        E (fun p => I p + (m : ℝ) * e) := by
      apply adaptiveExitAverage_mono _ _ _ _ _ _ (hw m x)
      intro c ω
      let b' := b m x c
      let i := cappedWalkPosition b'.1 k b'.2 ω
      let p : σ × ℤ × ℝ := (u m x c i, (i : ℤ) - b'.2, cappedWalkTime b'.1 1 k b'.2 ω)
      let J (q : σ × ℤ × ℝ) : ℝ := if h * (q.2.1 : ℝ) ≠ S 0 q.1 - S m p.1 then 1 else 0
      let L (q : σ × ℤ × ℝ) : ℝ :=
        if h * ((p.2.1 + q.2.1 : ℤ) : ℝ) ≠ S 0 q.1 - S (m + 1) x then 1 else 0
      have hp (q : σ × ℤ × ℝ) : L q ≤ I p + J q := by
        by_cases he₁ : h * (p.2.1 : ℝ) = S m p.1 - S (m + 1) x <;>
          by_cases he₂ : h * (q.2.1 : ℝ) = S 0 q.1 - S m p.1
        · have he : h * ((p.2.1 + q.2.1 : ℤ) : ℝ) = S 0 q.1 - S (m + 1) x := by
            push_cast
            linarith
          push_cast at he
          simp [L, I, J, he, he₁, he₂]
        · simp only [I, J, he₁, he₂, ne_self_iff_false, if_false, not_false_eq_true, if_true, zero_add]
          dsimp only [L]
          split <;> norm_num
        · simp only [I, J, he₁, he₂, ne_self_iff_false, if_false, not_false_eq_true, if_true, add_zero]
          dsimp only [L]
          split <;> norm_num
        · simp only [I, J, he₁, he₂, not_false_eq_true, if_true]
          dsimp only [L]
          split <;> norm_num
      have hmono := weightedAdaptiveWalkAverage_mono k m w b u p.1 hw L (fun q => I p + J q) hp
      rw [weightedAdaptiveWalkAverage_add, weightedAdaptiveWalkAverage_const _ _ _ _ _ _ hn] at hmono
      exact hmono.trans (add_le_add_left (ih (fun j hj => hlocal j (by omega)) p.1) _)
    change E _ ≤ _
    apply H.trans
    simp only [E, adaptiveExitAverage_add, adaptiveExitAverage_const _ _ _ _ _ _ (hn m x)]
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [hlocal m (Nat.lt_succ_self m) x]

private theorem weightedAdaptiveWalk_cdf_mismatch_le {σ ι : Type*} [Fintype ι] (k m : ℕ)
    (w : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ) (u : ℕ → σ → ι → ℕ → σ)
    (hw : ∀ j x c, 0 ≤ w j x c) (h a : ℝ) (f : σ → ℝ) (x : σ) :
    |weightedAdaptiveWalkAverage k m w b u x (fun s => if h * (s.2.1 : ℝ) ≤ a then 1 else 0) -
      weightedAdaptiveWalkAverage k m w b u x (fun s => if f s.1 ≤ a then 1 else 0)| ≤
      weightedAdaptiveWalkAverage k m w b u x (fun s => if h * (s.2.1 : ℝ) ≠ f s.1 then 1 else 0) := by
  let A (s : σ × ℤ × ℝ) : ℝ := if h * (s.2.1 : ℝ) ≤ a then 1 else 0
  let B (s : σ × ℤ × ℝ) : ℝ := if f s.1 ≤ a then 1 else 0
  let C (s : σ × ℤ × ℝ) : ℝ := if h * (s.2.1 : ℝ) ≠ f s.1 then 1 else 0
  have hp (s : σ × ℤ × ℝ) : A s ≤ B s + C s ∧ B s ≤ A s + C s := by
    by_cases he : h * (s.2.1 : ℝ) = f s.1
    · simp [A, B, C, he]
    · by_cases ha : h * (s.2.1 : ℝ) ≤ a <;> by_cases hb : f s.1 ≤ a <;>
        norm_num [A, B, C, he, ha, hb]
  have h₁ := weightedAdaptiveWalkAverage_mono k m w b u x hw A (fun s => B s + C s) (fun s => (hp s).1)
  have h₂ := weightedAdaptiveWalkAverage_mono k m w b u x hw B (fun s => A s + C s) (fun s => (hp s).2)
  rw [weightedAdaptiveWalkAverage_add] at h₁ h₂
  change |weightedAdaptiveWalkAverage k m w b u x A - weightedAdaptiveWalkAverage k m w b u x B| ≤
    weightedAdaptiveWalkAverage k m w b u x C
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem graphLatticeExitData_cdf_tendsto {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n))
    (hn : 0 < n) (h : ℝ) (hh : 0 < h) (D : GraphLatticeExitData (c := c) H G hn h)
    (x : Fin n → Fin c) (a : ℝ) :
    let b := fun j y => latticeExitBarriers (D.z j y)
    let u := fun j y a p =>
      Function.update y (exposureVertex n hn j) (latticeExitLabel (D.z j y) a p)
    Tendsto (fun k => weightedAdaptiveWalkAverage k n D.weight b u x
      (fun s => if h * (s.2.1 : ℝ) ≤ a then 1 else 0)) atTop (𝓝 (normalizedCDF c H G a)) := by
  classical
  let b := fun j y => latticeExitBarriers (D.z j y)
  let u := fun j y a p =>
    Function.update y (exposureVertex n hn j) (latticeExitLabel (D.z j y) a p)
  let S (j : ℕ) (y : Fin n → Fin c) :=
    ∑ i ∈ Finset.Ico j n, vertexIncrement H G (exposureVertex n hn i) y
  have hS₀ (χ : Fin n → Fin c) : S 0 χ = normalizedCount c H G χ := by
    rw [normalizedCount_eq_sum_vertexIncrement (by omega : 0 < r) (by omega : 0 < c)]
    simpa only [S, Nat.Ico_zero_eq_range] using sum_exposureVertex hn (fun v => vertexIncrement H G v χ)
  have hSn : S n x = 0 := by simp [S]
  have hstep (j : ℕ) (hj : j < n) (y : Fin n → Fin c) (a' : LatticeExitChoice (Fin c)) (p : ℕ) :
      S j (u j y a' p) - S (j + 1) y = (D.z j y (latticeExitLabel (D.z j y) a' p) : ℝ) * h := by
    have he (i : ℕ) (hi : i ∈ Finset.Ico (j + 1) n) :
        vertexIncrement H G (exposureVertex n hn i) (u j y a' p) =
          vertexIncrement H G (exposureVertex n hn i) y := by
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      apply vertexIncrement_eq_of_prefix H G
      intro v hv
      exact Function.update_of_ne
        (ne_of_lt (hv.trans_lt (exposureVertex_lt_of_gt hn hj hi₂ (by omega)))) _ _
    change (∑ i ∈ Finset.Ico j n, vertexIncrement H G (exposureVertex n hn i) (u j y a' p)) -
      (∑ i ∈ Finset.Ico (j + 1) n, vertexIncrement H G (exposureVertex n hn i) y) = _
    rw [Finset.sum_eq_sum_Ico_succ_bot hj, Finset.sum_congr rfl he]
    rw [show u j y a' p = Function.update y (exposureVertex n hn j)
      (latticeExitLabel (D.z j y) a' p) from rfl, D.representation]
    ring
  have hloc (j : Fin n) (y : Fin n → Fin c) :
      Tendsto (fun k => adaptiveExitAverage k D.weight b u j y (fun s =>
        if h * (s.2.1 : ℝ) ≠ S j s.1 - S (j + 1) y then 1 else 0)) atTop (𝓝 0) := by
    unfold adaptiveExitAverage
    have he (k : ℕ) (a' : LatticeExitChoice (Fin c)) (p : Fin k → Bool) :
        h * (((cappedWalkPosition (b j y a').1 k (b j y a').2 p : ℕ) : ℤ) - (b j y a').2 : ℤ) ≠
          S j (u j y a' (cappedWalkPosition (b j y a').1 k (b j y a').2 p)) - S (j + 1) y ↔
        ((cappedWalkPosition (b j y a').1 k (b j y a').2 p : ℕ) : ℤ) - (b j y a').2 ≠
          D.z j y (latticeExitLabel (D.z j y) a' (cappedWalkPosition (b j y a').1 k (b j y a').2 p)) := by
      rw [hstep j j.isLt, mul_comm h]
      constructor
      · intro hm heq
        exact hm (congrArg (fun q : ℤ => (q : ℝ) * h) heq)
      · intro hm heq
        apply hm
        exact_mod_cast (mul_right_cancel₀ hh.ne' heq)
    simpa only [he, b] using latticeExit_mismatch_tendsto (D.z j y) (D.weight j y)
      (D.zero_choice j y) (D.pair_choice j y)
  let Dbad (k : ℕ) := weightedAdaptiveWalkAverage k n D.weight b u x
    (fun s => if h * (s.2.1 : ℝ) ≠ normalizedCount c H G s.1 then (1 : ℝ) else 0)
  have hbad : Tendsto Dbad atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let e := ε / ((n : ℝ) + 1)
    have he : 0 < e := by dsimp [e]; positivity
    have H₁ (j : Fin n) (y : Fin n → Fin c) :
        ∀ᶠ k : ℕ in atTop, adaptiveExitAverage k D.weight b u j y (fun s =>
          if h * (s.2.1 : ℝ) ≠ S j s.1 - S (j + 1) y then 1 else 0) ≤ e :=
      ((hloc j y).eventually (eventually_lt_nhds he)).mono fun _ H => H.le
    have H₂ := (Filter.eventually_all).mpr fun j : Fin n => (Filter.eventually_all).mpr (H₁ j)
    rw [Filter.eventually_atTop] at H₂
    obtain ⟨K, hK⟩ := H₂
    refine ⟨K, fun k hk => ?_⟩
    have hloc' (j : ℕ) (hj : j < n) (y : Fin n → Fin c) :
        adaptiveExitAverage k D.weight b u j y (fun s =>
          if h * (s.2.1 : ℝ) ≠ S j s.1 - S (j + 1) y then 1 else 0) ≤ e :=
      hK k hk ⟨j, hj⟩ y
    have Hbad := weightedAdaptiveWalk_displacement_mismatch_le k n D.weight b u
      D.weight_nonneg D.weight_sum h e S hloc' x
    simp only [hS₀, hSn, sub_zero] at Hbad
    change Dbad k ≤ (n : ℝ) * e at Hbad
    have hnon : 0 ≤ Dbad k := by
      have hh' := weightedAdaptiveWalkAverage_mono k n D.weight b u x D.weight_nonneg
        (fun _ => 0) (fun s => if h * (s.2.1 : ℝ) ≠ normalizedCount c H G s.1 then 1 else 0)
        (fun _ => by dsimp only; split <;> norm_num)
      simpa only [weightedAdaptiveWalkAverage_const _ _ _ _ _ _ D.weight_sum, Dbad] using hh'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
    dsimp only [e] at Hbad
    apply Hbad.trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith
  have hstate := exposureLatticeWalk_state_tendsto hn (by omega : 0 < c) D.z D.weight h
    D.label_limit x (fun χ => if normalizedCount c H G χ ≤ a then 1 else 0)
  let F (k : ℕ) := weightedAdaptiveWalkAverage k n D.weight b u x
      (fun s => if h * (s.2.1 : ℝ) ≤ a then 1 else 0)
  let P (k : ℕ) := weightedAdaptiveWalkAverage k n D.weight b u x
      (fun s => if normalizedCount c H G s.1 ≤ a then 1 else 0)
  have hdiff : Tendsto (fun k => F k - P k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ hbad
    intro k
    exact weightedAdaptiveWalk_cdf_mismatch_le k n D.weight b u D.weight_nonneg h a
      (normalizedCount c H G) x
  have hP : Tendsto P atTop (𝓝 (normalizedCDF c H G a)) := by
    simpa only [P, b, u, normalizedCDF] using hstate
  simpa only [F, b, u, sub_add_cancel, zero_add] using hdiff.add hP

private theorem weightedAdaptiveWalkProbability_average {σ ι : Type*} [Fintype ι]
    (k m : ℕ) (weight : ℕ → σ → ι → ℝ) (b : ℕ → σ → ι → ℕ × ℕ)
    (u : ℕ → σ → ι → ℕ → σ) (x : σ) (f : σ × ℤ × ℝ → ℝ) :
    (∑ p : (Fin (exitWalkBudget k m) → Bool) × (Fin m → ι),
      weightedAdaptiveWalkProbability k m weight b u x p *
        f (weightedAdaptiveWalk k weight b u m x p.2 p.1).1) =
      weightedAdaptiveWalkAverage k m weight b u x f := by
  unfold weightedAdaptiveWalkProbability weightedAdaptiveWalkAverage fairPathAverage
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, mul_right_comm _ ((2 : ℝ) ^ exitWalkBudget k m)⁻¹,
    ← Finset.sum_mul]

private theorem graphLatticeExitData_compare {r n c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin n)) (hCopies : (copies H G).Nonempty)
    (hn : 0 < n) (h e a M : ℝ) (hh : 0 < h) (hhe : h ≤ e) (he : e ≤ 1 / 2)
    (D : GraphLatticeExitData (c := c) H G hn h)
    (hM : 8 * (martingaleFourthSum c H G + martingaleQuadraticVariance c H G) < M) :
    |normalizedCDF c H G a - fairWalkCDF (fairWalkGridIndex h 1) h a| ≤ M / e ^ 4 + 22 * e := by
  classical
  let x : Fin n → Fin c := fun _ => ⟨0, by omega⟩
  let b := fun j y => latticeExitBarriers (D.z j y)
  let u := fun j y q p =>
    Function.update y (exposureVertex n hn j) (latticeExitLabel (D.z j y) q p)
  have hb (k m : ℕ) : exitWalkBudget k m = m * k := by
    induction m with
    | zero => simp [exitWalkBudget]
    | succ m ih => simp [exitWalkBudget, ih, Nat.succ_mul]
  have hl : ∀ᶠ k : ℕ in atTop, fairWalkGridIndex h (1 + e ^ 2) ≤ exitWalkBudget k n := by
    filter_upwards [eventually_ge_atTop (fairWalkGridIndex h (1 + e ^ 2))] with k hk
    rw [hb]
    exact hk.trans (by simpa using Nat.mul_le_mul_right k (show 1 ≤ n by omega))
  have ht := graphLatticeExitData_timing hr hc H G hCopies hn h D x M hM
  have hv := graphLatticeExitData_cdf_tendsto hr hc H G hn h hh D x a
  dsimp only at ht hv
  apply le_of_tendsto ((hv.sub tendsto_const_nhds).abs)
  filter_upwards [hl, ht] with k hk htk
  let Ω := (Fin (exitWalkBudget k n) → Bool) × (Fin n → LatticeExitChoice (Fin c))
  let w (p : Ω) := weightedAdaptiveWalkProbability k n D.weight b u x p
  let R (p : Ω) := (weightedAdaptiveWalk k D.weight b u n x p.2 p.1).1
  have hp (p : Ω) : ∃ t : ℕ, ∃ ht : t ≤ exitWalkBudget k n,
      (R p).2.2 = (t : ℝ) ∧ (R p).2.1 =
        fairWalkDisplacement (fun j : Fin t => p.1 (Fin.castLE ht j)) := by
    obtain ⟨t, ht, htime, hdisp⟩ :=
      weightedAdaptiveWalk_consumed_prefix (Sum.inl ⟨0, by omega⟩) k n D.weight b u x p.2 p.1
    refine ⟨t, ht, htime, hdisp.trans ?_⟩
    congr 1
    funext j
    apply congrArg p.1
    apply Fin.ext
    exact Nat.zero_add _
  choose T hT htime hdisp using hp
  have hw : ∀ p, 0 ≤ w p := fun p =>
    weightedAdaptiveWalkProbability_nonneg k n D.weight b u D.weight_nonneg x p
  have hfair := weightedAdaptiveWalkProbability_fair k n D.weight b u D.weight_sum x
  have hcdf := latticeStoppedWalk_cdf_error _ w hw Prod.fst hfair T hT h e a hh hhe he hk
  have hleft :
      (∑ p : Ω, w p * (if h * (fairWalkDisplacement
        (fun j : Fin (T p) => p.1 (Fin.castLE (hT p) j)) : ℝ) ≤ a then (1 : ℝ) else 0)) =
        weightedAdaptiveWalkAverage k n D.weight b u x
          (fun s => if h * (s.2.1 : ℝ) ≤ a then 1 else 0) := by
    rw [← weightedAdaptiveWalkProbability_average]
    exact Finset.sum_congr rfl (fun p _ => by rw [← hdisp p])
  have hright :
      (∑ p : Ω, w p * (((T p : ℝ) * h ^ 2) - 1) ^ 2) =
        weightedAdaptiveWalkAverage k n D.weight b u x (fun s => (h ^ 2 * s.2.2 - 1) ^ 2) := by
    rw [← weightedAdaptiveWalkProbability_average]
    exact Finset.sum_congr rfl (fun p _ => by rw [← htime p, mul_comm (R p).2.2])
  change _ ≤ M / e ^ 4 + 22 * e
  change |_ - _| ≤ _ at hcdf
  rw [hleft, hright] at hcdf
  exact hcdf.trans (add_le_add_right (div_le_div_of_nonneg_right htk (by positivity)) _)

/-- The quantitative martingale normal approximation for the finite
coloring model. This is the Heyde–Brown input used in Section 3. -/
private theorem finite_coloring_martingale_normal_approximation :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (r n c : ℕ) (H : SimpleGraph (Fin r))
      (G : SimpleGraph (Fin n)), 2 ≤ r → 2 ≤ c → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤ K₀ *
          Real.rpow (martingaleFourthSum c H G + martingaleQuadraticVariance c H G)
            (1 / 5 : ℝ) := by
  classical
  refine ⟨23 * (16 : ℝ) ^ (1 / 5 : ℝ), by positivity, ?_⟩
  intro r n c H G hr hc hCopies
  have hn : 0 < n := by
    obtain ⟨F, hF⟩ := hCopies
    have hcard := copy_card hF
    have hle := Finset.card_le_univ F.1
    simp only [Fintype.card_fin, hcard] at hle
    omega
  obtain ⟨h₀, hh₀, HD⟩ := graphLatticeExitData_mesh hr hc H G hCopies hn
  let h (m : ℕ) := h₀ / ((m : ℝ) + 1)
  have hh (m : ℕ) : 0 < h m := by dsimp [h]; positivity
  have hz : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv] using
      (tendsto_const_nhds (x := h₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  let E := martingaleFourthSum c H G + martingaleQuadraticVariance c H G
  have hE : 0 ≤ E := add_nonneg (martingaleFourthSum_nonneg _ _ _)
    (martingaleQuadraticVariance_nonneg _ _ _)
  unfold kolmogorovDistance
  apply ciSup_le
  intro a
  have hbound (e M : ℝ) (he : 0 < e) (he' : e ≤ 1 / 2) (hM : 8 * E < M) :
      |normalizedCDF c H G a - normalCDF a| ≤ M / e ^ 4 + 22 * e := by
    have hclt := fairWalkCDF_tendsto _ h hz (fairWalkGridIndex_variance_tendsto h hh hz) a
    apply le_of_tendsto ((tendsto_const_nhds.sub hclt).abs)
    filter_upwards [hz.eventually (gt_mem_nhds he)] with m hm
    obtain ⟨D⟩ := HD m
    exact graphLatticeExitData_compare hr hc H G hCopies hn (h m) e a M
      (hh m) hm.le he' D hM
  have hpow (M : ℝ) (hM : 0 < M) : (M ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  by_cases hzero : E = 0
  · have herr : |normalizedCDF c H G a - normalCDF a| ≤ 0 := by
      by_contra hneg
      have hpos := lt_of_not_ge hneg
      let e := min (|normalizedCDF c H G a - normalCDF a| / 46) (1 / 2)
      have he : 0 < e := lt_min (by positivity) (by norm_num)
      have he' : e ≤ 1 / 2 := min_le_right _ _
      have hsmall : e ≤ |normalizedCDF c H G a - normalCDF a| / 46 := min_le_left _ _
      have Hbound := hbound e (e ^ 5) he he' (by rw [hzero, mul_zero]; positivity)
      have hquot : e ^ 5 / e ^ 4 = e := by field_simp; ring
      rw [hquot] at Hbound
      linarith
    exact herr.trans (by change 0 ≤ 23 * (16 : ℝ) ^ (1 / 5 : ℝ) * E ^ (1 / 5 : ℝ); positivity)
  · have hpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hzero)
    let e := (16 * E) ^ (1 / 5 : ℝ)
    have he : 0 < e := Real.rpow_pos_of_pos (by positivity) _
    have htarget : (23 * (16 : ℝ) ^ (1 / 5 : ℝ)) *
        (martingaleFourthSum c H G + martingaleQuadraticVariance c H G) ^ (1 / 5 : ℝ) = 23 * e := by
      change _ * E ^ (1 / 5 : ℝ) = _
      rw [mul_assoc, ← Real.mul_rpow (by norm_num : 0 ≤ (16 : ℝ)) hE]
    change |normalizedCDF c H G a - normalCDF a| ≤
      (23 * (16 : ℝ) ^ (1 / 5 : ℝ)) * E ^ (1 / 5 : ℝ)
    rw [htarget]
    by_cases he' : e ≤ 1 / 2
    · have Hbound := hbound e (16 * E) he he' (by linarith)
      have hquot : 16 * E / e ^ 4 = e := by
        rw [← hpow (16 * E) (by positivity)]
        change e ^ 5 / e ^ 4 = e
        field_simp
        ring
      rw [hquot] at Hbound
      linarith
    · have hcdf := normalizedCDF_mem_Icc (c := c) H G a
      have hnormal := normalCDF_mem_Icc a
      have hunit : |normalizedCDF c H G a - normalCDF a| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hcdf.1, hnormal.2], by linarith [hcdf.2, hnormal.1]⟩
      exact hunit.trans (by push_neg at he'; linarith)

/-- Theorem 1.4, with a constant uniform over patterns of order `r` and hosts. -/
theorem theorem_1_4 (r c : ℕ) (hr : 3 ≤ r) (hc : 2 ≤ c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
        H.Connected → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤
          K * Real.rpow (goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2)
            (1 / 20 : ℝ) := by
  obtain ⟨K₀, hK₀, hNormal⟩ := finite_coloring_martingale_normal_approximation
  exact join_error_of_martingale_approximation r c hr hc hK₀
    (fun H n G hCopies => hNormal r n c H G (by omega) hc hCopies)

/-- Theorem 1.5, the quantitative fourth-moment bound. -/
theorem theorem_1_5 (r c : ℕ) (hr : 3 ≤ r) (hc : 30 ≤ c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
        H.Connected → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤
          K * Real.rpow (fourthMoment c H G - 3) (1 / 20 : ℝ) := by
  obtain ⟨K, hK, hCLT⟩ := theorem_1_4 r c hr (by omega)
  let L := goodTupleCumulantFloor r c
  let M : ℝ := pairJoinMultiplicity r
  let C : ℝ := M ^ 2 / L
  have hL : 0 < L := by
    unfold L goodTupleCumulantFloor
    have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    positivity
  have hM : 0 < M := by unfold M pairJoinMultiplicity; positivity
  have hC : 0 < C := div_pos (pow_pos hM _) hL
  refine ⟨K * Real.rpow C (1 / 20 : ℝ), mul_pos hK (Real.rpow_pos_of_pos hC _), ?_⟩
  intro H n G hH hCopies
  apply fourthMoment_error_of_join_control hr H G hCopies hK hC (hCLT H n G hH hCopies)
  let v := countVariance c H G
  let Q := twoSharedJoinCount 2 H G
  let Δ := fourthMoment c H G - 3
  have hv : 0 < v := countVariance_pos (by omega) (by omega) H G hCopies
  have hQ : 0 < Q := twoSharedJoinCount_pos (by omega) H G hCopies
  have hlo : L * goodJoinCount H G / v ^ 2 ≤ Δ :=
    goodJoin_lower_fourthMoment hr hc H G hCopies
  have hΔ : 0 ≤ Δ := (div_nonneg (mul_nonneg hL.le (by unfold goodJoinCount; positivity))
    (sq_nonneg _)).trans hlo
  have hu : v ≤ M * Q := countVariance_upper_twoShared hr (by omega) H G
  have hsq : v ^ 2 ≤ M ^ 2 * Q ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hv.le hu _
  change goodJoinCount H G ≤ C * Δ * Q ^ 2
  have hbound : L * goodJoinCount H G ≤ Δ * (M ^ 2 * Q ^ 2) :=
    ((div_le_iff₀ (pow_pos hv _)).1 hlo).trans (mul_le_mul_of_nonneg_left hsq hΔ)
  calc
    goodJoinCount H G ≤ (Δ * (M ^ 2 * Q ^ 2)) / L :=
      (le_div_iff₀ hL).2 (by simpa only [mul_comm (goodJoinCount H G) L] using hbound)
    _ = C * Δ * Q ^ 2 := by unfold C; ring

/-- The asymptotic sufficiency stated following Theorem 1.5. -/
theorem normal_of_fourthMoment {r c : ℕ} (hr : 3 ≤ r) (hc : 30 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty) :
    Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3) →
      TendsToStandardNormal c H G := by
  intro hFourth x
  obtain ⟨K, hK, hbound⟩ := theorem_1_5 r c hr hc
  have hExcess : Tendsto (fun i => fourthMoment c H (G i) - 3) atTop (𝓝 0) := by
    simpa using hFourth.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))
  have hPowerContinuous : ContinuousAt (fun y : ℝ => Real.rpow y (1 / 20 : ℝ)) 0 := by
    exact Real.continuousAt_rpow_const 0 (1 / 20) (Or.inr (by norm_num))
  have hPower : Tendsto (fun i => Real.rpow (fourthMoment c H (G i) - 3) (1 / 20 : ℝ))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 20 : ℝ) ≠ 0)] using
      hPowerContinuous.tendsto.comp hExcess
  have hError : Tendsto
      (fun i => K * Real.rpow (fourthMoment c H (G i) - 3) (1 / 20 : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => K) atTop (𝓝 K)).mul hPower
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hError) ε hε] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((cdf_error_le_kolmogorov H (G i) x).trans
    (hbound H (n i) (G i) hH (hCopies i))) ((le_abs_self _).trans_lt hi)

/-- The fourth-moment characterization from §1.1. -/
theorem normal_iff_fourthMoment {r c : ℕ} (hr : 3 ≤ r) (hc : 30 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty) :
    TendsToStandardNormal c H G ↔
      Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3) :=
  ⟨theorem_1_7 hr (by omega) H hH G hCopies, normal_of_fourthMoment hr hc H hH G hCopies⟩

end
end MonochromaticSubgraphs
