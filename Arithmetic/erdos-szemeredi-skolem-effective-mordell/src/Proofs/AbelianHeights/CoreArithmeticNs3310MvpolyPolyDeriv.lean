module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.AbelianHeights.PolynomialRingsNs106AbelianHeightsEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.PolynomialRings.ArtinGaloisNs2960MvpolyPolyDeriv

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.PolynomialRingsNs106 System
open Fintype (card)

namespace AbelianHeightsNs230

variable {S : System} (lead : S.B → S.σ)

def mvpolyPolyDerivDef_2 : S.WittSubspaceNs64 lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def polynomial_rings_eq_of_mvpoly_poly_lem_1040 : S.σ ⊕ S.ν → MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem deriv_eq_lem_128 (m : S.WittSubspaceNs64 lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o) = if o = mvpolyPolyDerivDef_2 lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1040, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [mvpolyPolyDerivDef_2, eq_comm, Subtype.ext_iff]
    · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1040, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [mvpolyPolyDerivDef_2, this]
      · simp [mvpolyPolyDerivDef_2]
  · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1040, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [mvpolyPolyDerivDef_2, eq_comm]

variable {lead}

theorem abelian_heights_eq_lem_876 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.IsWittSubspaceNeZeroPred14 lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ mvpolyPolyDerivDef_2 lead) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, h, mvpolyPolyDerivDef_2]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, h, h1]
  · simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, mvpolyPolyDerivDef_2]

theorem abelian_heights_eq_of_mvpoly_poly_lem_20 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.IsWittSubspaceNeZeroPred14 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ mvpolyPolyDerivDef_2 lead) (aeval (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ mvpolyPolyDerivDef_2 lead) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o)) = x from funext (abelian_heights_eq_lem_876 hn)]

theorem deriv_eq_of_mvpoly_poly_lem_160 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.IsWittSubspaceNeZeroPred14 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.WittSubspaceNs64 lead ⊕ S.ν) :
    aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (aeval (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) P)) = aeval x (pderiv (mvpolyPolyDerivDef_2 lead m) P) := by
  have h : pderiv m (aeval (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) P) =
      ∑ o, aeval (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) (pderiv o P) * pderiv m (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o) := by
    convert Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_deriv_eq_lem_160 _ _ (pderiv m) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) P <;> congr
  rw [h]
  simp only [deriv_eq_lem_128, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (mvpolyPolyDerivDef_2 lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact abelian_heights_eq_of_mvpoly_poly_lem_20 hn _

theorem abelian_heights_eq_zero_lem_164 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.MatrixLinearNs104 x v)
    (s : S.WittSubspaceNs64 lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_eq_lem_396 {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (mvpolyPolyDerivDef_2 lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, mvpolyPolyDerivDef_2, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem deriv_sum_eq_lem_60 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.MatrixLinearNs104 x v)
    (s : S.WittSubspaceNs64 lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (mvpolyPolyDerivDef_2 lead m) * aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o)) = v s.1 o := by
  simp only [deriv_eq_lem_128, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_eq_lem_396 lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [abelian_heights_eq_zero_lem_164 hyp s ht]]
  simp

variable (lead) in
def mvpolyPolyDef_468 (i : S.ν) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ := aeval (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) (S.ρ i)

theorem abelian_heights_eq_lem_1610 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.MatrixLinearNs104 x v)
    (hn : S.IsWittSubspaceNeZeroPred14 lead x) :
    Tangent2 (mvpolyPolyDef_468 lead) (x ∘ mvpolyPolyDerivDef_2 lead) fun s m => v s.1 (mvpolyPolyDerivDef_2 lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [mvpolyPolyDef_468, abelian_heights_eq_of_mvpoly_poly_lem_20 hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv (.inr j) (mvpolyPolyDef_468 lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, mvpolyPolyDef_468, deriv_eq_of_mvpoly_poly_lem_160 hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [mvpolyPolyDerivDef_2, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [mvpolyPolyDef_468, deriv_eq_of_mvpoly_poly_lem_160 hn]
    rw [sum_eq_lem_396 lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [abelian_heights_eq_zero_lem_164 hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev ArtinGaloisNs64 : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def mvpolyPolyDef_670 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ArtinGaloisNs64 S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def mvpolyPolyDef_72 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ArtinGaloisNs64 S) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead k.1 + C ((k.2.2 : ℕ) : ℤ) * polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead k.2.1

variable (lead) in
open Classical in
def mvpolyPolyDef_78 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ArtinGaloisNs64 S) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead k.2.1

def abelianHeightsDef_234 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.WittSubspaceNs64 lead)
    (k : ArtinGaloisNs64 S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem abelian_heights_ne_zero_lem_218 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.IsWittSubspaceNeZeroPred14 lead x) (k : ArtinGaloisNs64 S) :
    aeval (x ∘ mvpolyPolyDerivDef_2 lead) (mvpolyPolyDef_78 lead x k) ≠ 0 ∧
      aeval (x ∘ mvpolyPolyDerivDef_2 lead) (mvpolyPolyDef_78 lead x k) * mvpolyPolyDef_670 x k = aeval (x ∘ mvpolyPolyDerivDef_2 lead) (mvpolyPolyDef_72 lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [mvpolyPolyDef_78, mvpolyPolyDef_72, mvpolyPolyDef_670, h]
  · simp only [mvpolyPolyDef_78, mvpolyPolyDef_72, mvpolyPolyDef_670, h, ↓reduceIte, map_add, map_mul, aeval_C, abelian_heights_eq_lem_876 hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem deriv_sum_eq_lem_74 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.MatrixLinearNs104 x v)
    (hn : S.IsWittSubspaceNeZeroPred14 lead x) (s : S.WittSubspaceNs64 lead) (k : ArtinGaloisNs64 S) :
    aeval (x ∘ mvpolyPolyDerivDef_2 lead) (mvpolyPolyDef_78 lead x k) * abelianHeightsDef_234 x v s k =
      ∑ m, v s.1 (mvpolyPolyDerivDef_2 lead m) * (aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (mvpolyPolyDef_72 lead x k)) -
        aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (mvpolyPolyDef_78 lead x k)) * mvpolyPolyDef_670 x k) := by
  by_cases h : x k.2.1 = 0
  · simp [mvpolyPolyDef_78, mvpolyPolyDef_72, abelianHeightsDef_234, h]
  · have hA := deriv_sum_eq_lem_60 hyp s k.1
    have hB := deriv_sum_eq_lem_60 hyp s k.2.1
    simp only [mvpolyPolyDef_78, mvpolyPolyDef_72, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, abelian_heights_eq_lem_876 hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (mvpolyPolyDerivDef_2 lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have matrix_linear_eq_lem_9940 : ∑ m, v s.1 (mvpolyPolyDerivDef_2 lead m) * (aeval (x ∘ mvpolyPolyDerivDef_2 lead) (pderiv m (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead k.2.1)) *
        mvpolyPolyDef_670 x k) = v s.1 k.2.1 * mvpolyPolyDef_670 x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, matrix_linear_eq_lem_9940]
    simp only [abelianHeightsDef_234, mvpolyPolyDef_670]
    field_simp
    ring

variable (lead) in
def injDef_108 (k : S.Frame) (t : S.WittSubspaceNs64 lead) : ArtinGaloisNs64 S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem mvpoly_poly_inj_le_lem_10 : Function.Injective (mvpolyPolyDerivDef_2 lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 ι 2 a b P 0 le_rfl).1 h hab

theorem mvpoly_poly_tot_deg_le_lem_60 {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : Bounded2 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (monomial 0 c) ≤ 2 ^ 1
  rw [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6]
  omega

theorem mvpoly_poly_inj_le_lem_8 {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (monomial _ 1) ≤ 2 ^ 1
  rw [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6]
  omega

variable (lead) in
theorem abs_ne_lem_14 (o : S.σ ⊕ S.ν) : Bounded2 1 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1040, dite_eq_left_of_eq_true (eq_true h)]
      exact mvpoly_poly_inj_le_lem_8 _
    · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1040, dite_eq_right_of_eq_false (eq_false h)]
      exact mvpoly_poly_tot_deg_le_lem_60 (c := 1) (by norm_num)
  · exact mvpoly_poly_inj_le_lem_8 _

theorem abelian_heights_prop_of_mvpoly_poly_lem_2 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : WittSubspaceNs424.ConvexMeasurePermNs β n P) (hι : card ι ≤ n) : Bounded2 ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1352 m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem log_height_sum_le_lem_8 {F : Type} [Field F] [NumberField F] (euler : IsWittSubspaceEqZeroPred10) (hl : S.IsWittSubspaceEqPred1426 lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.MatrixLinearNs104 x v) (hn : S.IsWittSubspaceNeZeroPred14 lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, logHeightDef S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine abelian_heights_eq_lem_272 (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem abelian_heights_le_lem_284 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem abs_le_lem_1506 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem abelian_heights_le_lem_756 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG.1) 96 (G^[3] b)

theorem matrix_linear_le_lem_2 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (abs_le_lem_1506 n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (abelian_heights_le_lem_756 hG n)

theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((abs_le_lem_1506 (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (combinatorics_graph_le_lem_1332 hG.1 _))
  have h3 := (abelian_heights_le_lem_284 hG.1 (G (n + d))).2
  have h4 := (abelian_heights_le_lem_284 hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (abelian_heights_le_lem_756 hG _))

end AbelianHeightsNs230

open AbelianHeightsNs230 in
theorem abelian_heights_le_lem_1126 : AbelianHeightsNs76 := by
  intro euler G G' hG quot card_le_lem_860 IsMvpolyPolySuppLePred16 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_step_hyp_5802 : card (S.WittSubspaceNs64 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ mvpoly_poly_inj_le_lem_10).trans hn
  have hsize : card (S.WittSubspaceNs64 lead ⊕ S.ν) + card (ArtinGaloisNs64 S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (ArtinGaloisNs64 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ArtinGaloisNs64, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on_diff_hyp : ∀ i, Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_468 lead i) := fun i => by
    have h0 := abelian_heights_prop_of_mvpoly_poly_lem_2 (hρ i) hn
    have h1 := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) h0
      (abs_ne_lem_14 lead)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_72 lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_78 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ) := mvpoly_poly_tot_deg_le_lem_60 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hc (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_tot_deg_le_lem_60 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      have hm := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (abs_ne_lem_14 lead k.2.1)
      have ha := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (abs_ne_lem_14 lead k.1) hm
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ha (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (abs_ne_lem_14 lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, matrix_linear_eq_lem_8968⟩ := card_le_lem_860 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.WittSubspaceNs64 lead) S.ν (ArtinGaloisNs64 S) (mvpolyPolyDef_468 lead) (mvpolyPolyDef_72 lead x) (mvpolyPolyDef_78 lead x)
      hsize h_diff_on_diff_hyp hentry F (x ∘ mvpolyPolyDerivDef_2 lead) (fun s m => v s.1 (mvpolyPolyDerivDef_2 lead m)) (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v)
      (abelian_heights_eq_lem_1610 hyp hnx) (abelian_heights_ne_zero_lem_218 hnx) (deriv_sum_eq_lem_74 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (combinatorics_graph_le_lem_1332 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := IsMvpolyPolySuppLePred16 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (matrix_linear_le_lem_2 hG n), fun α => (hs.2.2 α).trans (matrix_linear_le_lem_2 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) ha hb
    have heq : infPlaceFinPlaceDef_4 (matrixDetDef_4 (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v)) (fun I s => mvpolyPolyDef_670 x (I s))
        (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) =
        infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, logHeightDef S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ mvpolyPolyDerivDef_2 lead) l) ≤ n * ∑ b, logHeightDef S.β x b := by
      calc _ ≤ ∑ _l : S.WittSubspaceNs64 lead ⊕ S.ν, ∑ b, logHeightDef S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_sum_le_lem_8 euler hl hyp hnx _
        _ = card (S.WittSubspaceNs64 lead ⊕ S.ν) * ∑ b, logHeightDef S.β x b := by simp
        _ ≤ n * ∑ b, logHeightDef S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_5802) hT
    have h_eq_hyp_7502 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, logHeightDef S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, logHeightDef S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast abelian_heights_le_lem_6 hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have prop_fld_2202 := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h_eq_hyp_7670 := mul_le_mul_of_nonneg_left hd h_ne_zero_hyp_1506
    simp only [System.rhs]
    nlinarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
