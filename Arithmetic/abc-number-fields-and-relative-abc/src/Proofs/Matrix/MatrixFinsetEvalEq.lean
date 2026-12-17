module

public import Proofs.Measure.MeasureMatrixTendsto8
public import Proofs.General.AuxModule21

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs5586
open AuxStruct26 AuxStruct26.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ ι' κ' : Type}

theorem eq_of_matrix_lem_718 (t : Matrix κ ι ℤ) : aux_sym_9362 ℤ t = t := by ext; simp
theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_zero_lem_12 : aux_sym_9362 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem eq_of_matrix_lem_795 (t : Matrix κ ι ℤ) : aux_sym_9362 R (-t) = -aux_sym_9362 R t := by ext; simp
theorem aux_sym_4279 (f : κ → ι) : aux_sym_9362 R (aux_sym_10991 ℤ f) = aux_sym_10991 R f := aux_sym_10754 (Int.castRingHom R) f
theorem aux_sym_1172 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem eq_of_matrix_lem_606 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    aux_sym_9362 R (fromRows s t) = fromRows (aux_sym_9362 R s) (aux_sym_9362 R t) := fromRows_map ..
theorem eq_of_matrix_lem_46 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    aux_sym_9362 R (fromCols s t) = fromCols (aux_sym_9362 R s) (aux_sym_9362 R t) := fromCols_map ..
theorem eq_of_matrix_lem_131 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    aux_sym_9362 R (fromBlocks s 0 0 t) = fromBlocks (aux_sym_9362 R s) 0 0 (aux_sym_9362 R t) := by
  rw [aux_sym_9362, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem matrix_eq_lem_278 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • aux_sym_9362 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem eq_of_matrix_lem_223 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    aux_sym_254 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = aux_sym_254 s ⊥ ⊓ aux_sym_254 t ⊥ :=
  aux_eq_lem_16641 fun x => by simp [aux_sym_7577, funext_iff]

theorem le_of_matrix_lem_72 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    aux_decl_369 v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (aux_lem_91 _ ((h i).trans (aux_eq_lem_16223 V).ge)).trans (le_of_matrix_lem_94 _ V)

theorem eq_of_matrix_lem_54 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [aux_decl_369, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem eq_of_matrix_lem_307 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromBlocks v 0 0 v') (Sum.elim U U') = (aux_decl_369 v U).aux_sym_6126 (aux_decl_369 v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.aux_lem_78 (Sub.aux_sym_6126 _ _), e, matrix_eq_lem_72, aux_lem_36, aux_lem_36, ← eq_of_matrix_lem_54, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem aux_eq_lem_14214 (U : κ → M.Sub Unit) : Sub.aux_decl_151 U = aux_decl_369 (aux_sym_10991 R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => aux_sym_10991 R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [aux_sym_10991, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [eq_of_matrix_lem_548, e, Sub.aux_lem_78]

theorem of_matrix_lem_308 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.aux_sym_6126 X' ⊓ aux_sym_254 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ aux_sym_254 k ⊥).map p ⊓ (X' ⊓ aux_sym_254 k' ⊥).map p' := by
  refine aux_eq_lem_16641 fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [eq_of_matrix_lem_223, aux_sym_206, aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_5362, aux_sym_573, aux_sym_2933,
    aux_sym_7709, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure AuxNs236 (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [h_step_30785 : Fintype ρ]
  [h_step_49178 : Fintype κ]
  [h_step_10699 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] AuxNs236.h_step_30785 AuxNs236.h_step_49178 AuxNs236.h_step_10699

namespace AuxNs236
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : AuxStruct26.{u} R}

def eval (d : AuxNs236 A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (aux_decl_369 (aux_sym_9362 R d.v) (fun i => U (d.a i)) ⊓ aux_sym_254 (aux_sym_9362 R d.k) ⊥).map (aux_sym_9362 R d.p)

def gen (a : A) : AuxNs236 A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : AuxNs236 A ι) : AuxNs236 A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def aux_decl_208 (d d' : AuxNs236 A ι) : AuxNs236 A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_eq_lem_31 (a : A) : (gen a).eval U = U a := by
  change (aux_decl_369 (aux_sym_9362 R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ aux_sym_254 (aux_sym_9362 R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (aux_sym_9362 R (1 : Matrix Unit Unit ℤ)) = U a
  rw [matrix_eq_lem_242, matrix_eq_zero_lem_12, matrix_eq_lem, inf_top_eq, Sub.aux_lem_78, aux_decl_369, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.aux_lem_78 _

theorem eval_eq_lem_5 (t : Matrix κ ι ℤ) (d : AuxNs236 A ι) : (d.map t).eval U = (d.eval U).map (aux_sym_9362 R t) := by
  rw [eval, eval, Sub.aux_eq_lem_195, ← aux_sym_1172]; rfl

theorem eval_eq_lem_21 (d d' : AuxNs236 A ι) : (d.aux_decl_208 d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← of_matrix_lem_308, ← eq_of_matrix_lem_307, ← e, ← eq_of_matrix_lem_131, ← eq_of_matrix_lem_131, ← eq_of_matrix_lem_795,
    ← eq_of_matrix_lem_46, ← eq_of_matrix_lem_606, ← matrix_eq_zero_lem_12, ← eq_of_matrix_lem_46]
  rfl

theorem eval_eq_lem_73 {M : AuxStruct26.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : AuxNs457 (Set.range U) ι S) : ∃ d : AuxNs236 A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.aux_lem_415
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := matrix_eq_lem_278 k
  obtain ⟨c', p', hc', rfl⟩ := matrix_eq_lem_278 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, aux_sym_10991 ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [eq_of_matrix_lem_555 hc', eq_of_matrix_lem_911 hc, aux_eq_lem_14214, ← funext ha, ← aux_sym_4279 (R := ℚ)]
  rfl

theorem eval_lem_13 {M : aux_sym_3844.{u} R} (U : A → M.Sub Unit) (d : AuxNs236 A ι) : aux_sym_3844.aux_sym_6360 (M := M) (d.eval U) =
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (aux_sym_9362 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (aux_sym_9362 R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := aux_decl_369 (aux_sym_9362 R d.v) fun i => U (d.a i)
  have h₁ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 R d.k) X
  have h₂ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 R (fromRows d.k d.p)) X
  have h₃ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 R d.p) (X ⊓ aux_sym_254 (aux_sym_9362 R d.k) ⊥)
  rw [inf_assoc, ← eq_of_matrix_lem_223, ← eq_of_matrix_lem_606] at h₃
  rw [aux_sym_1172, aux_sym_1172, ← aux_lem_36, ← aux_lem_36, eval]
  linarith
end AuxNs236

end AuxNs5586
end aux_sym_4249
