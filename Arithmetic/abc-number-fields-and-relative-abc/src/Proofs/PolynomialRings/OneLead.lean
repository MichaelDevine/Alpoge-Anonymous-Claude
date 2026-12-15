import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs116
import Proofs.ArtinGalois.ArtinGaloisNs2960SymbolsMvpolyPolySupp
import Proofs.MatrixLinear.ArtinGaloisNs2960AbsEq338

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.One
open MvPolynomial NumberField PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.V.WittSubspaceNs48 (IsWittSubspacePropPred52)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

section FinrankStruct144
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def mvpolyPolyMvpolyDef (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end FinrankStruct144

def MatrixStruct32 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
    (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def MatrixSumStruct2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, mvpolyPolyMvpolyDef M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure WittSubspaceNs788 (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def WittSubspaceNs788.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S) :
    WittSubspaceNs788 ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

structure ComplexAnalyticNs64 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace ComplexAnalyticNs64
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : ComplexAnalyticNs64 σ s s' r) {S : Type}
  [CommRing S]
  (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)

def IsLinearRecurrenceEqZeroPred (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def artin_galois_exists_lem_16 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def forms : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def wittSubspaceDef_14 (i : Fin (s + r + 1)) : S := lead (κ.forms z) κ.τ i

def ArtinGaloisStruct12 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def polynomialRingsDef_106 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def wittSubspaceDef_20 : ArtinGaloisNs64 (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.ArtinGaloisStruct12 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then mvpolyPolyMvpolyDef (κ.forms z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.wittSubspaceDef_14 z (j.natAdd s).succ, 1 - κ.polynomialRingsDef_106 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else mvpolyPolyMvpolyDef (κ.forms z) κ.τ (j.natAdd s) l,
      κ.wittSubspaceDef_14 z (j.natAdd s).succ, κ.polynomialRingsDef_106 (s + j) - κ.polynomialRingsDef_106 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.wittSubspaceDef_14 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.wittSubspaceDef_14 z (j.natAdd s).castSucc,
      κ.polynomialRingsDef_106 (s + j + 1) - κ.polynomialRingsDef_106 (s + j), 0)

def wittSubspaceDef_534 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.wittSubspaceDef_14 z (Fin.last _) ^ l', κ.wittSubspaceDef_14 z ⟨s, by omega⟩ ^ l',
    l' * (κ.polynomialRingsDef_106 (s + r) - κ.polynomialRingsDef_106 s) - κ.artin_galois_exists_lem_16 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular2 (W : ℕ) : Prop := κ.IsLinearRecurrenceEqZeroPred W ∧ IsUnit (κ.ArtinGaloisStruct12 z) ∧ ∀ i, IsUnit (κ.wittSubspaceDef_14 z i)
end ComplexAnalyticNs64

structure WittSubspaceNs1054 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  artin_galois_eq_lem_7100 : ψ → ComplexAnalyticNs64 σ s s' r
  classes : WittSubspaceAtPrimeNs Φ (Bool × Bool) ψ (ArtinGaloisNs64 (σ ⊕ Fin r) r' r)

def PolynomialRingsRepresentsNs {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def WittSubspaceNs1054.ArtinGaloisNs1154 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
    (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      abelianHeightsDef_36 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, abelianHeightsDef_36 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, abelianHeightsDef_36 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else abelianHeightsDef_36 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, abelianHeightsDef_36 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.artin_galois_eq_lem_7100 f).Regular2 z W ∧ PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
      ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 z D W l') ∧
    ∀ i, PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i) ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 z i)

def IsMvpolyPolyIdealEqPred28 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : PolynomialRingsNs116 σ r)
  (𝓜 : ArtinGaloisNs80 γ 𝓛.s Φ Unit) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), MatrixLinearNs402 I c → IsWittSubspacePropPred52 𝓜 c T Θ v →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, MatrixLinearNs402 I c →
      WittInjStruct 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def IsWittSubspaceEqPred240 : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → MatrixSumStruct2 → IsWittMvpolyPolyExistsPred44 → WittSubspaceWeightNs4 → WittSubspaceHelpersNs → IsMvpolyPolyIdealEqPred28

end Arithmetic2.One

end

end

section

namespace Arithmetic2.One
open Matrix

section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)

theorem core_arithmetic_lt_of_sum_lem_2 {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl

theorem polynomial_rings_eq_lem_3164 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0)
    (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    mvpolyPolyMvpolyDef M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L :=
      M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) =
      τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j,
      M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← core_arithmetic_lt_of_sum_lem_2 i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _),
      Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul],
                                       zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self,
        Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)

theorem sum_exists_lem_296 : mvpolyPolyMvpolyDef M τ i (τ i) = lead M τ i.succ := by rw [mvpolyPolyMvpolyDef, Function.update_eq_self]

theorem sum_eq_zero_lem_122 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [← core_arithmetic_lt_of_sum_lem_2 i.2.le _ fun j hj => by
      rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by
      rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end

theorem polynomial_rings_eq_lem_7356 : MatrixSumStruct2 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := sum_eq_zero_lem_122 M τ i h
  ⟨c, h₁, h₂, polynomial_rings_eq_lem_3164 M τ i h₁ h₂ h₃⟩

theorem polynomial_rings_eq_lem_1288 : MatrixStruct32 := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n =>
      w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) →
      lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have mvpoly_poly_eventually_lem_2 : ∀ i a : Fin n, i ≤ a → w (mvpolyPolyMvpolyDef M τ i (τ a)) ≤ w (lead M τ i.succ) :=
      fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm),
          hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (mvpolyPolyMvpolyDef M τ i l) ≤
      w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := sum_eq_zero_lem_122 M τ i h
    have le : ∀ l, w (mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [polynomial_rings_eq_lem_3164 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact mvpoly_poly_eventually_lem_2 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans
        (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, polynomial_rings_eq_lem_3164 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h =>
      (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤
          2 ^ j * B ∧
        (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h =>
          absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := sum_eq_zero_lem_122 M τ j' (ne _)
      have hd := polynomial_rings_eq_lem_3164 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k) =
          ∑ k, M l k * c k + -((∑ k, M (τ j') k * c k) * (mvpolyPolyMvpolyDef M τ j' l / lead M τ j'.succ)) :=
              fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (mvpolyPolyMvpolyDef M τ j' l / lead M τ j'.succ))) ≤
          w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _)
              (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha =>
                         ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [sum_exists_lem_296, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← sum_exists_lem_296, polynomial_rings_eq_lem_3164 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le)
    ((w.nonneg _).trans (hB (τ i))))) (w.nonneg _), fun hw =>
        mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩

end Arithmetic2.One

end
