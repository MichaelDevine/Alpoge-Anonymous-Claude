module
public import Proofs.Matrix.MatrixDetFinsetIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def auxDef_3518 (A : M.Sub ι) : ℝ := aux_sym_6360 (⊤ : M.Sub ι) - aux_sym_6360 A

theorem aux_le_lem_7103 {A B : M.Sub ι} (h : A ≤ B) : auxDef_3518 B ≤ auxDef_3518 A :=
  sub_le_sub_left (aux_sym_3844.aux_sym_4351.monotone h) _

theorem eq_of_matrix_lem_591 (t : Matrix κ ι K) (B : M.Sub κ) :
    auxDef_3518 (M := M) (B.aux_sym_254 t) = auxDef_3518 B - auxDef_3518 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [aux_sym_3844.aux_eq_lem_6490, aux_sym_3844.aux_eq_lem_6490] at h
  simp only [AuxStruct315.rel, aux_eq_lem_4150, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [auxDef_3518]
  linarith

private theorem le_of_matrix_lem_69 (J : Matrix κ' κ K) (aux_sym_1139 : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    auxDef_3518 (C.map J) ≤ auxDef_3518 C := by
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 J (⊤ : M.Sub κ)
  have h2 := aux_sym_3844.eq_of_matrix_lem_354 J C
  have h3 := aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [aux_sym_1139] at h1
  simp only [auxDef_3518]
  linarith

theorem le_of_matrix_lem_156 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (aux_sym_1139 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    auxDef_3518 B' - auxDef_3518 (M := M) (B'.aux_sym_254 t') ≤ auxDef_3518 B - auxDef_3518 (M := M) (B.aux_sym_254 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [AuxStruct26.Sub.of_matrix_lem_4]
    exact sup_le_sup ht hB
  have := (aux_le_lem_7103 hC).trans (le_of_matrix_lem_69 J aux_sym_1139 _)
  rw [eq_of_matrix_lem_591 t B, eq_of_matrix_lem_591 t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sum_eq_lem_432 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    auxDef_3518 (AuxNs777.iInfDef_4 f A) = ∑ j, auxDef_3518 (A j) := by
  have htop : AuxNs777.iInfDef_4 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [AuxNs777.iInfDef_4, AuxStruct26.Sub.eq_of_matrix_lem_10, iInf_top]
  have h := AuxNs777.sum_eq_lem_615 hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [auxDef_3518, Finset.sum_sub_distrib, h, AuxNs777.sum_eq_lem_615 hf A]

theorem sum_eq_lem_685 (A : J → M.Sub ι) : auxDef_3518 (M := M) (AuxStruct26.Sub.aux_decl_151 A) = ∑ j, auxDef_3518 (A j) := by
  simp only [auxDef_3518, aux_sym_3844.sum_eq_lem_443, Finset.sum_sub_distrib, aux_sym_3844.aux_eq_lem_930, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem i_inf_sum_le_of_matrix_lem {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, auxDef_3518 (B x v) - auxDef_3518 (⨅ v, B x v)) ≤ ∑ l, auxDef_3518 (E l) - auxDef_3518 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      aux_sym_47 M.W J' z ((s, v), x) = aux_sym_47 M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [aux_sym_9294, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_step_18954 : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have aux_sym_1139 : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (AuxStruct26.Sub.aux_iff_lem_16.2 fun y _ => ⟨aux_sym_47 M.W S' y, trivial, by rw [aux_sym_2966, h_step_18954, aux_sym_324]⟩)
  have ht : map J' (map (aux_sym_10991 K Prod.fst) (⊤ : M.Sub ι)) ≤ map (aux_sym_10991 K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => aux_sym_47 M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [aux_eq_lem_8387, hJ', Function.comp_apply]
  have hB' : (AuxStruct26.Sub.aux_decl_151 E).map J' ≤ AuxStruct26.Sub.aux_decl_151 fun x => AuxStruct26.Sub.aux_decl_151 (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine AuxStruct26.Sub.aux_sym_46.2 fun x => AuxStruct26.Sub.aux_sym_46.2 fun v => ?_
    have := AuxStruct26.Sub.aux_iff_lem_16.1 (hB x v) ⟨_, AuxStruct26.Sub.aux_sym_46.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (AuxStruct26.Sub.aux_decl_151 E).aux_sym_254 (aux_sym_10991 K Prod.fst) = ⨅ l, E l := AuxStruct26.Sub.ext fun z => by
    simp only [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46, AuxNs777.i_inf_iff_lem, Function.comp_apply]
  have h2 : (AuxStruct26.Sub.aux_decl_151 fun x => AuxStruct26.Sub.aux_decl_151 (B x)).aux_sym_254 (aux_sym_10991 K fun q : (τ × V) × X => (q.1.1, q.2)) =
      AuxStruct26.Sub.aux_decl_151 fun x => ⨅ v, B x v := AuxStruct26.Sub.ext fun z => by
    simp only [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46, AuxNs777.i_inf_iff_lem, Function.comp_apply]
  have key := le_of_matrix_lem_156 aux_sym_1139 ht hB'
  rw [h1, h2] at key
  simp only [sum_eq_lem_685] at key
  rw [Finset.sum_sub_distrib]
  linarith

end AuxNs1156
end aux_sym_4249.aux_sym_1256
