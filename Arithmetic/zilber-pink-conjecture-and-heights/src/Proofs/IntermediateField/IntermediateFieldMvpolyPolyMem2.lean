import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.I
open MvPolynomial
open aux_sym_9078.aux_sym_3096

section
variable {σ L : Type} [Field L] [CharZero L] {m X Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L}
  {ev : aux_sym_4464 T →+* ℂ}

theorem aux_mem_lem_80 (h : AuxNs400 S X Z T ξ ev N) (i) : ξ i ∈ aux_sym_4464 T := by
  have := mul_mem (aux_mem_lem_207 T (N : ℚ)⁻¹) (h.hs i).aux_sym_6480
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this

theorem norm_le_of_ring_hom_complex_lem_18 (h : AuxNs400 S X Z T ξ ev N) (φ : aux_sym_4464 T →+* ℂ) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ∀ i, ‖val φ (T i)‖ ≤ ρ) (i) : ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := by
  have := (h.hs i).2 φ ρ h1 h2
  rw [aux_lem_585 φ (natCast_mem _ N) (aux_mem_lem_80 h i), norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simpa using Nat.succ_le_of_lt h.pos)).trans this

theorem aux_le_lem_5343 {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {a}
    (ha : a ∈ IntermediateField.adjoin K (Set.range ξ)) :
    (minpoly K a).natDegree ≤ Module.finrank K (IntermediateField.adjoin K (Set.range ξ)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range ξ) fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
    (⟨a, ha⟩ : IntermediateField.adjoin K (Set.range ξ)))).ge.trans
    (minpoly.natDegree_le _)

theorem aux_sym_2988 (h : AuxNs400 S X Z T ξ ev N) {a} (ha : a ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)) :
    aux_sym_377 T a ≤ X := by
  have := h.basis.isAlgebraic_field
  exact (aux_le_lem_5343 ha).trans h.rank

end

theorem rel (p1 : aux_sym_3096.aux_sym_918) (st : aux_sym_3096.auxDef_13006) : auxDef_3761 := fun m => ⟨5, fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX aux_sym_5944 f hf e => by
  have a1 := aux_mem_lem_80 h
  have v : ∀ φ : aux_sym_4464 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [aux_lem_585 φ (pow_mem (natCast_mem _ N) _) (aux_sym_8037 _ a1 f), aux_lem_531 φ (natCast_mem _ N),
      aux_sym_10227 φ a1]
    simp
  have aux_sym_5336 := Nat.mul_le_mul_right Y hX
  have aux_sym_5555 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ aux_sym_5944)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (aux_sym_2988 h (mul_mem (pow_mem (natCast_mem _ N) _) (aux_sym_8037 _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans aux_sym_5555) aux_sym_5555
    (by rw [v, funext h.aux_sym_4299, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_le_of_ring_hom_complex_lem_18 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩

theorem prod_mem_lem_28 {ι σ : Type} (s : Finset ι) (k : ι → σ) : aux_sym_4958 (∏ c ∈ s, X (k c)) s.card 1 :=
  fun t ρ _ h => by
    simp only [map_prod, aeval_X, norm_prod, one_mul, ← Finset.prod_const]
    gcongr with c
    exact h _

theorem aux_lem_27108 (r : auxDef_3761) : complexDef_207 := fun g M m => by
  obtain ⟨c, H⟩ := r m
  refine ⟨(2 * g + 2) * c, fun σ _ L _ _ _ S X Z T ξ ev N I t h aux_sym_9368 aux_sym_5944 => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ aux_sym_5944⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, aux_sym_4958 f D B → aux_sym_4958 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_step_28263 _ (((p.mono d le_rfl).aux_sym_60 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := aux_sym_4958.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (prod_mem_lem_28 T I.u)) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (prod_mem_lem_28 T I.u')) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).aux_sym_60 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).aux_sym_60 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, h1, h2, h3, h4, q⟩
    refine ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (aux_sym_4958.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := aux_sym_4257 c
      have := aux_sym_4257 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

end aux_sym_9078.aux_sym_6091.I
