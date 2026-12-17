import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldPlaceMvpolyLe15

set_option autoImplicit false

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037

namespace aux_sym_7646.E
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem AuxNs825.aux_sym_2835 (o : AuxStruct3) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K] {F : aux_sym_6570 s N K} (h : AuxNs2921 n d a b F) :
    ∃ G : Fin (s + 1) → aux_sym_123 N K, (∀ j, (G j).IsHomogeneous d) ∧ gen G = gen (aux_sym_6351 d F) ∧ AuxNs2921 n d a b (aux_sym_3187 G) ∧
      ∀ j α, (G j).coeff α = 0 ∨ ∃ γ ∈ F.support, (G j).coeff α = F.coeff γ := by
  obtain ⟨G₀, e₀, h₀⟩ := o.fld_2015 s N n d a b K F h
  obtain ⟨⟨e, -, he⟩, tb⟩ := o.aux_sym_6351 s N d
  obtain ⟨G, g1, g2⟩ := AuxNs825.aux_sym_287 (aux_sym_6351 d F) h.rank
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => by
    rcases g1 j with z | ⟨β, z⟩
    · rw [z]
      exact isHomogeneous_zero _ _ _
    · rw [← z]
      exact (tb K F h.aux_sym_3079).1 β
  obtain ⟨α, hα⟩ := ne_zero_iff.1 h.ne
  have m : ∀ j, G₀ j ∈ Submodule.span K (Set.range G) := fun j => by
    have := (o.aux_sym_3187 s N d K G₀ fun j => ((h₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).2).2.2.2.1 α j
    rw [← e₀, Submodule.smul_mem_iff _ hα] at this
    exact Submodule.span_le.2 (Set.range_subset_iff.2 g2) this
  choose M hM using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (m j)
  have e1 := (o.aux_sym_3187 s N d K G hom).2.2.2.2.2.1 (Matrix.of M)
  rw [show (fun j => ∑ i, Matrix.of M j i • G i) = G₀ from funext hM, ← e₀] at e1
  have d0 : (Matrix.of M).det ≠ 0 := fun z => h.ne (by rw [e1, z, map_zero, zero_mul])
  refine ⟨G, hom, le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (g2 β))), ?_, fun j β => ?_⟩
  · rcases g1 j with z | z
    · rw [z]
      exact zero_mem _
    · exact Ideal.subset_span z
  · have := (((o.fld_484 s N n d a b K F).1 h).2.1 (Units.mk0 _ (inv_ne_zero d0))).1
    rwa [Units.val_mk0, e1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ d0, map_one, one_mul] at this
  · refine or_iff_not_imp_left.2 fun n0 => ?_
    rcases g1 j with z | ⟨γ, z⟩
    · exact (n0 (by rw [z]; rfl)).elim
    · rw [← z, he] at n0 ⊢
      exact ⟨_, mem_support_iff.2 n0, rfl⟩

theorem AuxNs825.aux_decl_213 {s N d σ : ℕ} {K : Type} [Field K] {F : aux_sym_6570 s N K} (h : auxDef_4469 d F) (l : s + N + d ≤ σ) : F.support.card ≤ 2 ^ ((σ + 1) * σ) := by
  refine (Finset.card_le_card h).trans ?_
  unfold finsetSumDef_19
  refine (Finset.card_filter_le _ _).trans ((AuxNs825.card _).trans (Nat.pow_le_pow_right two_pos ?_))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_add]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem aux_lem_19468 : AuxStruct3 → AuxStruct338 → complexDef_376 → AuxNs3287 auxDef_12402 → finrankRingHomAlgHomDef_2 := by
  intro o e gi aux_sym_6762
  obtain ⟨c, cc, hc⟩ := aux_sym_6762 (fun _ _ => 0) (Computable.const 0)
  have k := fun {f g : ℕ → ℕ} => (e.fld_1204 f g).2
  have c1 : Computable fun σ => 2 ^ ((σ + 1) * σ) := (k (.const 2) (k Computable.succ .id).2.1).2.2.1
  have c2 : Computable fun σ => c (σ + 2 ^ ((σ + 1) * σ)) := cc.comp (k .id c1).1
  refine ⟨fun σ => c (σ + 2 ^ ((σ + 1) * σ)) * (2 ^ ((σ + 1) * σ) + 1) ^ c (σ + 2 ^ ((σ + 1) * σ)) + c (σ + 2 ^ ((σ + 1) * σ)) + 3,
    (k (k (k c2 (k (k c1 (.const 1)).1 c2).2.2.1).2.1 c2).1 (.const 3)).1, fun σ s N n d a b K _ _ F le _ ge φ H H1 hF => ?_⟩
  have T1 := AuxNs825.aux_decl_213 ge.aux_sym_3079 (σ := σ) (by omega)
  replace hc := hc (σ + 2 ^ ((σ + 1) * σ))
  beta_reduce
  generalize c (σ + 2 ^ ((σ + 1) * σ)) = c₁ at hc ⊢
  generalize 2 ^ ((σ + 1) * σ) = T at hc T1 ⊢
  obtain ⟨G₁, hom, aux_sym_10007, aux_sym_3431, co⟩ := AuxNs825.aux_sym_2835 o ge
  obtain ⟨x, hx⟩ : ∃ x : (aux_sym_384 s N →₀ ℕ) → 𝓞 K, ∀ α, algebraMap (𝓞 K) K (x α) = F.coeff α := ⟨fun α => ⟨_, (hF α).1⟩, fun _ => rfl⟩
  choose G hG using fun j => AuxNs825.lift (algebraMap (𝓞 K) K) (p := G₁ j) fun α => (co j α).elim (fun z => ⟨0, (map_zero _).trans z.symm⟩)
    fun ⟨γ, _, z⟩ => ⟨x γ, (hx γ).trans z.symm⟩
  have e1 : aux_sym_10091 (φ.comp (algebraMap (𝓞 K) K)) G = aux_sym_10091 φ G₁ := funext fun j => (map_map _ _ _).symm.trans (congrArg (map φ) (hG j))
  have hom' : ∀ j, (aux_sym_10091 φ G₁ j).IsHomogeneous d := fun j => (hom j).map φ
  have ap := (gi s N n d a b _ hom').1 (by
    rw [← (o.aux_sym_3187 s N d K G₁ hom).2.2.2.2.2.2.1 ℂ φ]
    exact ((o.fld_484 s N n d a b K _).2 ℂ φ).2 aux_sym_3431)
  obtain ⟨y, aux_sym_2778, y2⟩ : ∃ y : Fin F.support.card → 𝓞 K, (∀ i, ∃ α, y i = x α) ∧ ∀ α ∈ F.support, ∃ i, y i = x α :=
    ⟨fun i => x (F.support.equivFin.symm i), fun i => ⟨_, rfl⟩, fun α m => ⟨F.support.equivFin ⟨α, m⟩, by simp only [Equiv.symm_apply_apply]⟩⟩
  have ev : ∀ (ι : K →+* ℂ) (P : MvPolynomial _ ℤ), aeval (fun i => ι (y i)) P = ι (aeval y P : 𝓞 K) := fun ι P =>
    comp_aeval_apply y (ι.comp (algebraMap (𝓞 K) K)).toIntAlgHom P |>.symm
  obtain ⟨l, lc, pt⟩ := hc ⟨s, N, n, d, a, b, 0, _, aux_sym_10091 φ G₁, fun i => φ (y i), 0⟩
    ⟨(by omega : s + N + n + d + a + b + 0 + F.support.card ≤ σ + T), fun j => (hom' j).totalDegree_le.trans (by omega)⟩
  have cf : ∀ j, AuxStruct101 (aux_sym_6188 fun i => φ (y i)) d (aux_sym_10091 φ G₁ j) := fun j => ⟨(hom' j).totalDegree_le, fun α => by
    rw [aux_sym_10091, coeff_map]
    rcases co j α with z | ⟨β, m, z⟩
    · exact .inl (by rw [z, map_zero])
    · obtain ⟨i, t⟩ := y2 β m
      exact .inr ⟨i, by rw [z, ← hx, ← t]⟩⟩
  have aux_sym_6077 : auxDef_6866 n a b l (aux_sym_10091 φ G₁) fun i => φ (y i) := pt (fun e _ => ap e) cf
  obtain ⟨u, u0, ⟨P, aux_sym_8391, rfl⟩, ⟨e', -, γ, aux_sym_3081⟩, pc⟩ := aux_sym_6077
  obtain ⟨α, hα⟩ := ne_zero_iff.1 ge.ne
  obtain ⟨-, aux_sym_3055, aux_sym_2416⟩ := (e.fld_641 _ P c₁).2.2 (((e.fld_641 _ P l).2.2 aux_sym_8391).1 c₁ lc)
  have hy : ∀ (ι : K →+* ℂ) β, ‖ι (x β)‖ ≤ H := fun ι β => (congrArg (fun w => ‖ι w‖) (hx β)).trans_le ((hF β).2 ι)
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  obtain ⟨D, aux_sym_1531, D1, z, hz⟩ := AuxNs825.aux_sym_2804 (x := aeval y P * x α) (B := aux_sym_2926 (c₁ * (T + 1) ^ c₁ + (0 + (c₁ + 1)) + 1) (finrank ℚ K) H)
    (mul_ne_zero (fun z => u0 ((ev φ P).trans (by rw [z]; exact map_zero (φ.comp (algebraMap (𝓞 K) K))))) fun z => hα (by rw [← hx, z, map_zero])) fun ι => by
      have a0 : ∀ i, ‖ι (y i)‖ ≤ H := fun i => (aux_sym_2778 i).elim fun β t => by rw [t]; exact hy ι β
      have a1 := AuxNs825.aux_sym_2124 (z := fun i => ι (y i)) (m := c₁ * (T + 1) ^ c₁) H1 a0 aux_sym_3055 (aux_sym_2416.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ((Fintype.card_fin _).trans_le T1)) _)))
      have aux_sym_8407 := e.aux_sym_9467 0 0 _ 0 (c₁ + 1) H H r1 H1
      have aux_sym_6691 := e.aux_sym_9467 (c₁ * (T + 1) ^ c₁) (0 + (c₁ + 1)) _ 0 (c₁ * (T + 1) ^ c₁) H H r1 H1
      have H0 := zero_le_one.trans H1
      rw [ev] at a1
      refine ((congrArg norm (map_mul (ι.comp (algebraMap (𝓞 K) K)) _ _)).trans (norm_mul _ _)).trans_le
        ((mul_le_mul a1 (hy ι α) (norm_nonneg _) ((norm_nonneg _).trans a1)).trans (le_trans ?_ aux_sym_6691.2.2.2.1))
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul aux_sym_6691.2.1 ((pow_le_pow_left₀ H0 aux_sym_8407.1 _).trans aux_sym_8407.2.2.2.2.1) (pow_nonneg H0 _) (H0.trans aux_sym_6691.1)
  have hD : (D : K) = algebraMap (𝓞 K) K (aeval y P) * F.coeff α * algebraMap (𝓞 K) K z := by rw [← hx, ← map_mul, ← map_mul, ← hz, map_natCast]
  rw [← e1] at aux_sym_3081 pc
  refine ⟨D, l, e', G, γ, _, aux_sym_1531, D1.trans ((e.aux_sym_9467 _ 0 _ 0 0 H H r1 H1).2.2.2.2.2.1.trans_eq (congrArg (aux_sym_2926 · _ H) (by omega))), (ap 0).1.2,
    fun j => .of_map (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by rw [hG]; exact hom j), (congrArg gen (funext hG)).trans aux_sym_10007, ⟨α, hα, ?_⟩,
    ?_, aux_sym_3081, pc⟩
  · rw [hD, mul_right_comm, mul_div_cancel_right₀ _ hα, ← map_mul]
    exact RingOfIntegers.isIntegral_coe _
  · rintro t ⟨Q, -, q⟩
    refine ⟨x α * z * aeval y Q, ?_⟩
    have q' := (ev φ Q).symm.trans (q.trans (congrArg (· * t) (ev φ P)))
    change φ (algebraMap (𝓞 K) K _) = _
    rw [← map_natCast φ, hD]
    simp only [map_mul, hx]
    linear_combination (φ (F.coeff α) * φ (algebraMap (𝓞 K) K z)) * q'

end aux_sym_7646.E
