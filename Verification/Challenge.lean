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
/-! Standalone definitions and statements for comparison with the paper.
This module depends only on mathlib and contains no proof placeholders. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ColoringChallenge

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

def theorem_1_4 : Prop :=
  ∀ (r c : ℕ) (hr : 3 ≤ r) (hc : 2 ≤ c),
    ∃ K : ℝ, 0 < K ∧
      ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
        H.Connected → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤
          K * Real.rpow (goodJoinCount H G / (twoSharedJoinCount 2 H G) ^ 2)
            (1 / 20 : ℝ)

def theorem_1_5 : Prop :=
  ∀ (r c : ℕ) (hr : 3 ≤ r) (hc : 30 ≤ c),
    ∃ K : ℝ, 0 < K ∧
      ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
        H.Connected → (copies H G).Nonempty →
        kolmogorovDistance c H G ≤
          K * Real.rpow (fourthMoment c H G - 3) (1 / 20 : ℝ)

def theorem_1_7 : Prop :=
  ∀ {r c : ℕ} (hr : 3 ≤ r) (hc : 2 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty),
    TendsToStandardNormal c H G →
      Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3)

def theorem_5_1 : Prop :=
  ∀ (r c m : ℕ) (hr : 3 ≤ r) (hc : 2 ≤ c) (hm : 0 < m),
    ∃ C : ℝ, ∀ (H : SimpleGraph (Fin r)) (n : ℕ) (G : SimpleGraph (Fin n)),
      H.Connected → (copies H G).Nonempty → absoluteMoment c m H G ≤ C

def normal_of_fourthMoment : Prop :=
  ∀ {r c : ℕ} (hr : 3 ≤ r) (hc : 30 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty),
    Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3) →
      TendsToStandardNormal c H G

def normal_iff_fourthMoment : Prop :=
  ∀ {r c : ℕ} (hr : 3 ≤ r) (hc : 30 ≤ c)
    (H : SimpleGraph (Fin r)) (hH : H.Connected)
    {n : ℕ → ℕ} (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hCopies : ∀ i, (copies H (G i)).Nonempty),
    TendsToStandardNormal c H G ↔
      Tendsto (fun i => fourthMoment c H (G i)) atTop (𝓝 3)

end
end ColoringChallenge
