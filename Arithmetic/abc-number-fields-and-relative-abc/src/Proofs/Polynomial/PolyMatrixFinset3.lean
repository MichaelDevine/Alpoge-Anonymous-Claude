module

public import Proofs.Matrix.MatrixDetSubmoduleIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def auxDef_3518 (A : M.Sub ι) : ℝ := aux_sym_6360 (⊤ : M.Sub ι) - aux_sym_6360 A

theorem aux_le_lem_7103 {A B : M.Sub ι} (h : A ≤ B) : auxDef_3518 B ≤ auxDef_3518 A := sub_le_sub_left (aux_sym_4351.monotone h) _

theorem eq_of_matrix_lem_591 (t : Matrix κ ι K) (B : M.Sub κ) :
    auxDef_3518 (M := M) (B.aux_sym_254 t) = auxDef_3518 B - auxDef_3518 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := eq_of_matrix_lem_354 t (⊤ : M.Sub ι)
  have h₂ := eq_of_matrix_lem_354 (M := M) t (B.aux_sym_254 t)
  have h₃ := aux_eq_lem_14465 (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [aux_eq_lem_36, inf_eq_right.2 (aux_lem_427 t bot_le)] at h₂
  simp only [auxDef_3518]
  linarith

theorem le_of_matrix_lem_156 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (aux_sym_1139 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    auxDef_3518 B' - auxDef_3518 (M := M) (B'.aux_sym_254 t') ≤ auxDef_3518 B - auxDef_3518 (M := M) (B.aux_sym_254 t) := by
  have h₁ := eq_of_matrix_lem_591 (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : auxDef_3518 (M := M) (aux_sym_254 J (map t' ⊤ ⊔ B')) ≤ auxDef_3518 (M := M) (map t ⊤ ⊔ B) :=
    aux_le_lem_7103 (iff_of_matrix_lem_7.1 (by rw [AuxStruct26.Sub.of_matrix_lem_4]; exact sup_le_sup ht hB))
  rw [aux_sym_1139, top_sup_eq, auxDef_3518.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [eq_of_matrix_lem_591, eq_of_matrix_lem_591 t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sum_eq_lem_432 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    auxDef_3518 (AuxNs777.iInfDef_4 f A) = ∑ j, auxDef_3518 (A j) := by
  have top : AuxNs777.iInfDef_4 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (AuxNs777.aux_iff_lem_922 f).2 fun _ => aux_lem_554 _
  simp only [auxDef_3518, Finset.sum_sub_distrib]
  rw [← top, AuxNs777.sum_eq_lem_615 hf, AuxNs777.sum_eq_lem_615 hf]

theorem sum_eq_lem_685 (A : J → M.Sub ι) : auxDef_3518 (M := M) (AuxStruct26.Sub.aux_decl_151 A) = ∑ j, auxDef_3518 (A j) := by
  have e : AuxStruct26.Sub.aux_decl_151 A = AuxNs777.iInfDef_4 (fun j i => (i, j)) A :=
    aux_eq_lem_16641 fun _ => aux_sym_46.trans (AuxNs777.aux_iff_lem_922 _).symm
  rw [e]
  exact sum_eq_lem_432 ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem i_inf_sum_le_of_matrix_lem {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, auxDef_3518 (B x v) - auxDef_3518 (⨅ v, B x v)) ≤ ∑ l, auxDef_3518 (E l) - auxDef_3518 (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have h_step_21226 (F : ι × L → M.W) (φ : X × V) :
      (fun j => aux_sym_47 M.W 𝒥 F (j, φ)) = aux_sym_47 M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, aux_sym_9294, Fintype.sum_prod_type]
  have key := le_of_matrix_lem_156 (M := M) (t := aux_sym_10991 K (Prod.fst : ι × L → ι))
    (t' := aux_sym_10991 K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := AuxStruct26.Sub.aux_decl_151 E)
    (B' := AuxStruct26.Sub.aux_decl_151 fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : aux_sym_254 (aux_sym_10991 K (Prod.fst : ι × L → ι)) (AuxStruct26.Sub.aux_decl_151 E) = (⨅ l, E l : M.Sub ι) :=
      aux_eq_lem_16641 fun F => aux_iff_lem_777.trans (aux_sym_46.trans (AuxNs777.i_inf_iff_lem (x := F)).symm)
    have e' : aux_sym_254 (aux_sym_10991 K fun k : τ × X × V => (k.1, k.2.1)) (AuxStruct26.Sub.aux_decl_151 fun φ : X × V => B φ.1 φ.2) =
        AuxStruct26.Sub.aux_decl_151 fun x => (⨅ v, B x v : M.Sub τ) := aux_eq_lem_16641 fun _ => by
      simp only [aux_iff_lem_777, aux_sym_46, AuxNs777.i_inf_iff_lem, Prod.forall]
      rfl
    rwa [e, e', sum_eq_lem_685, sum_eq_lem_685, sum_eq_lem_685, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine eq_of_matrix_lem_8 (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine aux_iff_lem_1537.2 ⟨fun k => aux_sym_47 M.W (J k.2) F k.1, aux_lem_554 _, funext fun k => ?_⟩
    rw [aux_eq_lem_8387]
    exact (congrFun (h_step_21226 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact aux_sym_46.2 fun φ => h_step_21226 F φ ▸ hB φ.1 φ.2 ⟨_, aux_sym_46.1 hF _, rfl⟩

end AuxNs1156
end aux_sym_4249.aux_sym_1256
