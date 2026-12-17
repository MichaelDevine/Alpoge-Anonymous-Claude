module
public import Proofs.Measure.MeasureMatrixTendsto16
public import Proofs.General.AuxModule21

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs5586
open AuxStruct26 AuxStruct26.Sub Matrix
universe u

private theorem aux_iff_lem_161 {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ ι' κ' : Type}

theorem eq_of_matrix_lem_718 (t : Matrix κ ι ℤ) : aux_sym_9362 ℤ t = t := by ext; simp
theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_zero_lem_12 : aux_sym_9362 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem eq_of_matrix_lem_795 (t : Matrix κ ι ℤ) : aux_sym_9362 R (-t) = -aux_sym_9362 R t := Matrix.map_neg _ Int.cast_neg t
theorem aux_sym_4279 (f : κ → ι) : aux_sym_9362 R (aux_sym_10991 ℤ f) = aux_sym_10991 R f := aux_sym_10754 (Int.castRingHom R) f
theorem aux_sym_1172 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 R (s * t) =
    aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem eq_of_matrix_lem_606 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    aux_sym_9362 R (fromRows s t) = fromRows (aux_sym_9362 R s) (aux_sym_9362 R t) := by ext (i | i) j <;> rfl
theorem eq_of_matrix_lem_46 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    aux_sym_9362 R (fromCols s t) = fromCols (aux_sym_9362 R s) (aux_sym_9362 R t) := by ext i (j | j) <;> rfl
theorem eq_of_matrix_lem_131 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    aux_sym_9362 R (fromBlocks s 0 0 t) = fromBlocks (aux_sym_9362 R s) 0 0 (aux_sym_9362 R t) := by
  ext (i | i) (j | j) <;> simp
theorem matrix_eq_lem_278 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • aux_sym_9362 ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem eq_of_matrix_lem_223 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    aux_sym_254 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = aux_sym_254 s ⊥ ⊓ aux_sym_254 t ⊥ :=
  Sub.aux_eq_lem_16641 fun x => by simp only [Sub.aux_iff_lem_49, Sub.iff_of_matrix_lem, Sub.aux_sym_334, aux_sym_7577,
      aux_iff_lem_161]

theorem le_of_matrix_lem_72 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    aux_decl_369 v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.le_of_matrix_lem_94 (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.aux_eq_lem_16223] at this
  exact this.trans fun _ hx => Sub.aux_lem_614.2 fun j => h i (Sub.aux_lem_614.1 hx j)

theorem eq_of_matrix_lem_54 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  simp only [Sub.aux_decl_369]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_of_matrix_lem_307 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromBlocks v 0 0 v') (Sum.elim U U') = (aux_decl_369 v U).aux_sym_6126 (aux_decl_369 v' U') := by
  classical
  have hl : aux_decl_369 (fromRows v (0 : Matrix ι' κ R)) U =
      (aux_decl_369 v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.aux_lem_36, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : aux_decl_369 (fromRows (0 : Matrix ι κ' R) v') U' =
      (aux_decl_369 v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.aux_lem_36, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, eq_of_matrix_lem_54, hl, hr, ← Sub.matrix_eq_lem_72,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.aux_lem_78]

theorem aux_eq_lem_14214 (U : κ → M.Sub Unit) : Sub.aux_decl_151 U = aux_decl_369 (aux_sym_10991 R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => aux_sym_10991 R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [aux_sym_10991, one_apply, eq_comm]
  rw [Sub.eq_of_matrix_lem_548, e, Sub.aux_lem_78]

theorem of_matrix_lem_308 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.aux_sym_6126 X' ⊓ aux_sym_254 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ aux_sym_254 k ⊥).map p ⊓ (X' ⊓ aux_sym_254 k' ⊥).map p' := Sub.aux_eq_lem_16641 fun y => by
  simp only [Sub.aux_sym_206, Sub.aux_iff_lem_49, Sub.aux_iff_lem_1132, Sub.iff_of_matrix_lem, Sub.aux_sym_334, aux_sym_7577,
      aux_sym_5362,
    aux_sym_573, aux_sym_2933, aux_sym_7709, add_zero, zero_add, aux_iff_lem_161, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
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
  have h0 : aux_sym_254 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (aux_sym_9362 R (1 : Matrix Unit Unit ℤ))
      (aux_decl_369 (aux_sym_9362 R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ aux_sym_254 (aux_sym_9362 R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, matrix_eq_lem_242, matrix_eq_zero_lem_12, h0, inf_top_eq, Sub.aux_lem_78]
  simp only [Sub.aux_decl_369, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.aux_lem_78]

theorem eval_eq_lem_5 (t : Matrix κ ι ℤ) (d : AuxNs236 A ι) :
    (d.map t).eval U = (d.eval U).map (aux_sym_9362 R t) := by
  unfold eval
  rw [Sub.aux_eq_lem_195, ← aux_sym_1172]
  rfl

theorem eval_eq_lem_21 (d d' : AuxNs236 A ι) : (d.aux_decl_208 d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (aux_sym_9362 R (fromCols d.p 0)) (aux_decl_369 (aux_sym_9362 R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ aux_sym_254 (aux_sym_9362 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, eq_of_matrix_lem_46, eq_of_matrix_lem_131, eq_of_matrix_lem_606, eq_of_matrix_lem_131, eq_of_matrix_lem_46,
      eq_of_matrix_lem_795, matrix_eq_zero_lem_12,
    eq_of_matrix_lem_307, of_matrix_lem_308]
  rfl

theorem eval_eq_lem_73 {M : AuxStruct26.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : AuxNs457 (Set.range U) ι S) : ∃ d : AuxNs236 A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (AuxStruct26.eval_iff_lem U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.aux_lem_415
  obtain ⟨c, k', hc, rfl⟩ := matrix_eq_lem_278 k
  obtain ⟨c', p', hc', rfl⟩ := matrix_eq_lem_278 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, aux_sym_10991 ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.eq_of_matrix_lem_555 hc', Sub.eq_of_matrix_lem_911 hc]
  show Sub.map _ (aux_decl_369 (aux_sym_9362 ℚ (aux_sym_10991 ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [aux_sym_4279, ← aux_eq_lem_14214, e]

theorem eval_lem_13 {M : aux_sym_3844.{u} R} (U : A → M.Sub Unit) (d : AuxNs236 A ι) : aux_sym_3844.aux_sym_6360 (M := M) (d.eval U) =
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (aux_sym_9362 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (aux_sym_9362 R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, aux_sym_1172, aux_sym_1172, eq_of_matrix_lem_606, ← Sub.aux_lem_36, ← Sub.aux_lem_36]
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 (M := M) (aux_sym_9362 R d.p) ((aux_decl_369 (aux_sym_9362 R d.v) fun i => U (d.a i)) ⊓ aux_sym_254 (aux_sym_9362 R d.k) ⊥)
  have h2 := aux_sym_3844.eq_of_matrix_lem_354 (M := M) (aux_sym_9362 R d.k) (aux_decl_369 (aux_sym_9362 R d.v) fun i => U (d.a i))
  have h3 := aux_sym_3844.eq_of_matrix_lem_354 (M := M) (fromRows (aux_sym_9362 R d.k) (aux_sym_9362 R d.p)) (aux_decl_369 (aux_sym_9362 R d.v) fun i => U (d.a i))
  rw [eq_of_matrix_lem_223, ← inf_assoc] at h3
  linarith
end AuxNs236

end AuxNs5586
end aux_sym_4249
