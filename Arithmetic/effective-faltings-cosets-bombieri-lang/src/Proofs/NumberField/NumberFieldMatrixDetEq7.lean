import Proofs.NumberField.NumberFieldPlaceMvpolyMem6
import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule2
import Proofs.Matrix.MatrixDetComplex59
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixIff2
import Proofs.Matrix.MatrixFinsetSum7
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixExists
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero4

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92
namespace AuxNs4304.AuxNs2639

open NumberField Module Finset AuxNs237

variable {n : ℕ} {K : intermediateFieldDef_13} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (AuxNs2861 n)}

omit [NumberField K] in
private theorem aux_lem_14282 (int : IsIntegral ℤ (auxDef_281 β δ)) :
    ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem norm_iff_lem_7 (int : IsIntegral ℤ (auxDef_281 β δ)) {g m : ℕ} {c : AuxNs5881 g k m}
    (v : c.AuxNs91 K ν) (nine : 9 ∣ k)
    {A : SchemeStruct7 K} (d : c.AuxNs566 A) :
      c.aux_decl_507 K (2 * auxDef_281 β δ) ∧ c.AuxStruct145 K (3 * auxDef_281 β δ) ↔
      ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e (auxDef_281 β δ)‖ = 1 → auxDef_2373 A w := by
  obtain ⟨x, hx⟩ := aux_lem_14282 int
  rw [auxDef_281, ← hx]
  exact (and_congr (v.aux_iff_lem_1946 d x) (v.norm_iff_of_number_field_lem nine (fun B _ _ => aux_lem_29781 B) d x)).trans
    (norm_iff_lem_13 x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem aux_le_lem_7196 : (discr K).natAbs ≤ detSumDef_2 T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, AuxNs77.aux_lem_25276 table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) :=
    Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a)
    (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ =>
      (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (AuxNs77.norm_le_of_ring_hom_complex_lem_6 table hM σ i)
          (AuxNs77.norm_le_of_ring_hom_complex_lem_6 table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card,
      finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem aux_mem_lem_477 : ∀ z ∈ K, ringHomPrimeDef_8 (detSumDef_2 T δ b) z :=
  (aux_lem_26626 K _).2 fun _ _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (aux_le_lem_7196 table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (auxDef_281 β δ))
include δ₀ int

theorem norm_eq_of_ring_hom_prime_lem_2 (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p)
    (hp : detSumDef_2 T δ b < p) :
    ‖ι (auxDef_281 β δ)‖ = 1 ∧ ‖ι (2 * auxDef_281 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := aux_lem_14282 int
  have x₀ : x ≠ 0 :=
    fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [detSumDef_2, AuxNs77.sum_eq_lem_138 table, ← Algebra.norm_eq_matrix_det, ← hx,
    ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (AuxNs43.norm_iff_lem_4.1 o)).not_gt
      lt
  have one : ‖ι (auxDef_281 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K aux_sym_7787) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [auxDef_281, ← hx]
    exact le_antisymm (aux_sym_9762.norm_le_lem_302 (ι.comp (algebraMap K aux_sym_7787)) x)
      (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (aux_sym_9762.norm_le_lem_302 _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by
    omega))⟩

omit table δ₀ in
theorem aux_mem_lem_2606 (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : AuxNs5881 g k m,
    c.AuxNs91 K ν ∧
    c.aux_decl_507 K (2 * auxDef_281 β δ) ∧ c.AuxStruct145 K (3 * auxDef_281 β δ) ∧
      ∀ A : SchemeStruct7 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A) :
    ∀ x ∈ out, ∃ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A ∧ AuxNs5676 (x.aux_decl_158 β) A :=
      fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, aux_sym_7209⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.aux_lem_18434
  ⟨A, ⟨dim.trans_le hg, (norm_iff_lem_7 int valid nine d).1 ⟨two, three⟩⟩, aux_sym_7209 A d⟩

theorem aux_mem_lem_2308 {S : ℕ} (bound : aux_sym_388 (b + n) (detSumDef_2 T δ b) S)
    (hk : (auxDef_9525 (b + n) S).factorial = k)
    (hH : auxDef_13821 (b + n) (detSumDef_2 T δ b) S + 2 * aux_sym_608 b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : AuxNs5881 g k m), c.AuxNs91 K (detSumDef_2 T δ b) →
      c.aux_decl_507 K (2 * auxDef_281 β δ) →
      c.AuxStruct145 K (3 * auxDef_281 β δ) → c.aux_sym_270 H → 2 * aux_sym_608 g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : SchemeStruct7 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A)
    (A : SchemeStruct7 K) (good : aux_decl_507 b (auxDef_281 β δ) A) : ∃ x ∈ out, AuxNs5676 (x.aux_decl_158 β) A := by
  have := bound.aux_sym_2098 K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, detSumDef_2]
    omega) (aux_le_lem_7196 table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (norm_eq_of_ring_hom_prime_lem_2 table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (norm_iff_lem_7 int valid (hk ▸ aux_lem_29918 _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le,
      q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (aux_le_lem_9293 (mul_ne_zero (by
        decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

end AuxNs4304.AuxNs2639
