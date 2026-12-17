import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.MvPolynomial.MvpolyMatrixFinrank16
import Proofs.Matrix.MatrixComplexFinset2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078.aux_sym_6091 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_918
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem eval_lem {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem aux_decl_66 (a2 : F.ringHomSubfieldComplexDef_3) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, aux_sym_1247⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (aux_sym_1247 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem aux_lem_9260 (a2 : F.ringHomSubfieldComplexDef_3) : aux_sym_8132 := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact aux_sym_1323 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨aux_sym_9620, fun m => aux_decl_66 a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), aux_sym_4065⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans aux_sym_4257) aux_sym_4257 (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, aux_sym_1492])
  have r2 := (aux_sym_9620.map σ.toRingHom).sub aux_sym_9620
  have aux_sym_1252 : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := aux_sym_4065 p u
    rw [w, eval_lem aux_sym_9620, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, aux_sym_4065 τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, aux_sym_1252 τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 aux_sym_1252))

theorem aux_lem_4512 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← eq_of_complex_lem_256, Int.cast_natCast]
theorem aux_eq_lem_5501 {M : ℕ} : aux_sym_9820 M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [aux_sym_9820, aux_lem_4512]; congr 1; push_cast; ring

theorem aux_decl_514 (dq : aux_sym_8132) (t0 : aux_sym_8380) : mvpolyFinsetOptionDef_7 := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := aux_eq_lem_5501 (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (aux_sym_6119 g M)) ℤ →+* MvPolynomial (aux_sym_6119 g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (aux_sym_6119 g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (aux_sym_6119 g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ aux_sym_5808 g | aux_sym_9136 M τ c₀ ≠ 0}, RingHom.ker ((eval (aux_sym_177 M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → eval (aux_sym_177 M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → eval (aux_sym_177 M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have aux_sym_3582 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (aux_sym_3582 c₀) (one_mem _)) fun τ _ b => by simp [aux_sym_177, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (aux_sym_5808 g) (aux_sym_9136 M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, aux_sym_6589, w⟩ := Subfield.mem_closure_iff.1 (aux_sym_1492 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v aux_sym_6589, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (aux_sym_3582 i) _)
    obtain ⟨b, aux_sym_3389, -, aux_sym_8407⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ =>
        ⟨a * b, mul_ne_zero a0 aux_sym_3389, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem aux_sym_8407 a1, add_mem (mul_mem aux_sym_8407 a2) (mul_mem a1 aux_sym_6691)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at aux_sym_8407
    have := hx _ aux_sym_8407 fun τ a _ => by
      rw [map_mul, show aux_sym_177 M c₀ τ = (aux_sym_9136 M τ c₀)⁻¹ • aux_sym_9136 M τ from funext fun _ => div_eq_inv_mul _ _, eval_lem aux_sym_1323,
        aux_sym_4257 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left aux_sym_3389
  replace one : s * aux_sym_9136 M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [aux_sym_177, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem aux_eq_lem_3646 {N : ℕ} {A : AuxNs196 g ℤ} (h : AuxNs1940 N A 1) (a : AuxStruct24 g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem aux_lem_19765 (τ : aux_sym_3628 g) (a n : AuxStruct24 g) {N : ℕ} (h : 0 < N) : (aux_sym_5344 τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (aux_sym_251 n a / N) * aux_sym_5344 τ fun i => (a i : ℚ) / N := by
  have := aux_lem_17960 τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (eq_of_complex_lem_13 (2 * aux_sym_178 n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [aux_sym_178, aux_sym_251, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def aux_sym_2016 {M : ℕ} (c : aux_sym_6119 g M) : AuxStruct24 g := fun i => ((c i : ℕ) : ℤ)
theorem aux_eq_lem_4366 {M : ℕ} (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_9136 M τ c = aux_sym_5344 τ fun i => (aux_sym_2016 c i : ℚ) / M := by simp [aux_sym_9136, aux_sym_2016]
theorem aux_eq_lem_8768 (l : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : aux_sym_3191 (2 * l) τ a = aux_sym_5344 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [aux_sym_3191]; congr 1; funext i; push_cast; ring

theorem aux_lem_31993 (aux_sym_1247 : AuxNs459) (aux_sym_10718 : ringHomComplexDef_24) : auxDef_5028 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, aux_sym_9823, _, c, _, _, _, _, _, _, B⟩ := lv
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, aux_sym_5336, aux_sym_5555⟩ := g1 σ τ hτ
  obtain ⟨r, aux_sym_3657⟩ := aux_eq_lem_10596 (aux_sym_5555.symm.trans (show σ (aux_sym_9820 M) = aux_sym_9820 M by rw [aux_eq_lem_5501, map_pow, hz]))
  have aux_sym_9236 : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at aux_sym_3657; linear_combination aux_sym_3657
  have aux_sym_1945 : AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [aux_sym_5336]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, h_step_15108, hκ⟩ := mk.val
  have n1 : ∀ c, σ (aux_sym_9136 M τ c) = κ * aux_sym_9136 M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := aux_eq_lem_3646 aux_sym_1945 (aux_sym_2016 c)
    rw [aux_eq_lem_4366, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      aux_lem_19765 _ _ _ M0, ← aux_eq_lem_4366, aux_sym_251, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ aux_sym_2850,
      aux_lem_5761, one_mul]
  have aux_sym_7014 : aux_sym_9136 M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have aux_sym_619 : aux_sym_9136 M τ' c₀ ≠ 0 := fun z => by simpa [aux_sym_177, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero aux_sym_619 aux_sym_7014, funext fun c => by
    have := hr c
    rw [aux_sym_177, aux_sym_177, map_div₀, n1, n1, mul_div_mul_left _ _ h_step_15108] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ aux_sym_619]⟩
  obtain ⟨ε, e1, e2⟩ := aux_eq_lem_12459 aux_sym_1247 γ (B.aux_sym_6874 γ hγ)
  rw [← e2 _ mk.tgt] at aux_sym_619 ⊢
  have aux_sym_1112 := of_ring_hom_complex_lem_66 aux_sym_10718 mk ε (.inl (aux_sym_7137 (aux_sym_9823.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : AuxNs1940 (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : AuxNs196 g ℤ) ▸ aux_sym_10034 e1 (aux_sym_7137 d aux_sym_1945)
  refine ⟨_, aux_sym_1112, aux_sym_10467 (aux_sym_1112.aux_sym_6375 _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, h_step_15108, hκ⟩ := aux_sym_1112.val
  obtain ⟨n, hn⟩ := aux_eq_lem_3646 c2 (aux_sym_2016 c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + aux_sym_251 n (aux_sym_2016 c₀) = M * s := ⟨(-aux_sym_251 n (aux_sym_2016 c₀) % M).toNat, -(-aux_sym_251 n (aux_sym_2016 c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N aux_sym_3759 hN a => ?_⟩
  rw [aux_decl_215, aux_decl_215, map_div₀, aux_eq_lem_8768, aux_eq_lem_8768, hκ _ N aux_sym_3759 (by convert hN using 1; ring), aux_eq_lem_4366 τ, hκ M _ p2 dvd_rfl, hn,
    aux_lem_19765 _ _ _ M0, ← aux_eq_lem_4366, mul_div_mul_left _ _ h_step_15108, div_mul_eq_div_div_swap, div_eq_iff (aux_ne_zero_lem_866 _), mul_right_comm,
    aux_lem_4512, ← aux_lem_32162, eq_of_complex_lem_13 (b := 0) s, aux_eq_lem_5043, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem aux_lem_27078 (m : aux_sym_5475.complexDef_634) : auxDef_3082 := fun g y => (m g y).1.1

end aux_sym_9078.aux_sym_10572
