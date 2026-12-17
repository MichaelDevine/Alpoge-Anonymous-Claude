import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.Matrix.MatrixRingHomComplexEq9
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498
open L (aux_sym_10576 det_ne_zero_lem_7)
namespace aux_sym_8729
variable {D : AuxStruct54} {d M n : ℕ} {α β : aux_sym_5046 D.n ℚ}
theorem aux_lem_24915 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 M A B ↔ ∃ X : aux_sym_5046 n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem aux_eq_lem_4995 (e : ℕ) (A : aux_sym_5046 n ℤ) : aux_sym_3395 ((e : ℤ) • A) = (e : ℚ) • aux_sym_3395 A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem aux_eq_lem_3650 (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A + B) = aux_sym_3395 A + aux_sym_3395 B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem aux_decl_336 {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem aux_lem_24660 (h : aux_sym_10430 D D d α) {A : aux_sym_5046 D.n ℤ} (e : aux_sym_3395 A = α) (c : aux_sym_2711 M A 1) : ∃ γ ∈ D.aux_sym_5807 M, γ.1 = A := by
  have k := congrArg det (aux_sym_10576.aux_sym_9261 (L := D.L) h.2.1.1 (aux_eq_lem_8832 h))
  rw [det_mul, det_mul, det_transpose, ← e, show (aux_sym_3395 A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (det_ne_zero_lem_7 (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (aux_sym_9261 D.L ℚ).det = 1 * (aux_sym_9261 D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := aux_lem_11536 h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← aux_eq_lem_7136, mul_nonsing_inv _ u, aux_sym_1308])).symm
  exact ⟨γ, aux_iff_lem_611.2 ⟨a, c⟩, rfl⟩
theorem aux_decl_310 (h' : aux_sym_10430 D D d β) {A B W : aux_sym_5046 D.n ℤ} (a : aux_sym_3395 A = (d : ℚ) • α) (b : aux_sym_3395 B = (d : ℚ) • β) (c : aux_sym_2711 (M * d ^ 2) A (W * B)) :
    ∃ G, aux_sym_3395 G = α * β⁻¹ ∧ aux_sym_2711 M G W := by
  obtain ⟨B', b'⟩ := (aux_iff_lem_2089.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := aux_lem_24915.1 c
  refine ⟨W + (M : ℤ) • (X * B'), aux_decl_336 (K := ℚ) h'.1 ?_, aux_lem_24915.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, aux_eq_lem_3650, aux_eq_lem_3650, aux_eq_lem_4995, aux_eq_lem_4995, aux_eq_lem_7136, aux_eq_lem_7136, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, aux_eq_lem_8832 h', mul_one]
  congr 2
  push_cast
  ring
theorem aux_sym_369 (h : aux_sym_10430 D D d α) : D.AuxNs199 D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, aux_eq_lem_8832 h, aux_eq_lem_14076 h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end aux_sym_8729
open aux_sym_8729
theorem aux_sym_8713 : finsetDef_40 := fun D => by
  refine ⟨fun M γ m => ⟨aux_lem_11085 m, (aux_iff_lem_611.1 m).2, aux_eq_lem_2869 γ, fun M' c => aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, aux_eq_lem_8832 h, aux_eq_lem_14076 h⟩, aux_lem_33225 h, fun _ _ => aux_lem_5129 h, fun _ _ => aux_eq_lem_3146 h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, aux_sym_10430 D D d α → aux_sym_3395 (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | aux_sym_10430 D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : aux_sym_10430 D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | aux_sym_10430 D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | aux_sym_10430 D D d α}) h
    obtain ⟨G, g, c⟩ := aux_decl_310 (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := aux_lem_24660 (aux_lem_5129 h (aux_lem_33225 h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, aux_eq_lem_14076 h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        aux_sym_10576.aux_sym_9261 (L := D.L) h.2.1.1 (aux_eq_lem_8832 h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := aux_sym_8218 c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ aux_sym_8218 c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show aux_sym_8218 c ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 c =
        ((c ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [aux_sym_9261, aux_sym_8218, mulVec, dotProduct], e] at p
    simp at p
end aux_sym_6671.aux_sym_2206
