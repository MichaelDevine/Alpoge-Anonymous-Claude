import Proofs.MvPolynomial.MvpolyPolyMatrixEq95
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly154

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.aux_sym_8648.N
open Set Function aux_sym_6671.aux_sym_7961.P aux_sym_6671.AuxNs6506 NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
open aux_sym_2206 (aux_sym_1752 aux_sym_10607 aux_sym_6522)
open aux_sym_4729 aux_sym_4729.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem eval_iff_of_ring_hom_subring_lem {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem aux_lem_3344 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : aux_sym_10005 R (f ∘ ρ) (f a)) : aux_sym_10005 R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem aux_sym_7224 {ρ : τ → A} {a : A} (h : aux_sym_10005 R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem aux_lem_4905 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {m : T.aux_sym_6412} {s : AuxNs6498.AuxNs38} {l : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem aux_mem_lem_2394 {O : Subring aux_sym_4014} {R : ℕ} (h : ∀ z, aux_sym_1701 R z → z ∈ O) {f : T.R} (p : M.aux_sym_5458 m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (aux_sym_7081 i) _)
theorem exists_of_ring_hom_complex_lem_4 (pt : auxDef_2992) (a : AuxStruct28 o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, AuxNs199 a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.toAuxStruct8).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := aux_lem_110 p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem aux_sym_216 (pt : auxDef_2992) {C₀ C : D.AuxNs171} (h_step_12675 : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : AuxNs3532.aux_sym_9993 C o m ε) {r : ℕ} (a : Fin r → AuxStruct28 o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, aux_sym_10430 (a i) (a j)) {K : aux_sym_2206.aux_sym_6424}
    (aux_sym_4889 : FiniteDimensional ℚ K) (j : K →+* aux_sym_4014) (hj : ∀ a, (j a).1 = a) (h_step_53987 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → aux_sym_4014} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (aux_sym_9261 s.L ℤ).det.natAbs ∣ N₀) (aux_sym_5719 : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : aux_sym_4014)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring aux_sym_4014} (hO : O = .closure (range ϑ))
    (aux_sym_10007 : ∀ b : 𝓞 K, j b ∈ O) (aux_sym_5928 : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.aux_sym_176 c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap aux_sym_4014 T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (h_step_2713 : T.k ≤ R₀) (h_step_32192 : aux_sym_9917 R₀ ξ)
    (aux_sym_7980 : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → aux_sym_10607 (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, AuxNs199 (a i).P 𝒬 e g) → aux_sym_10607 (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        mvpolyRingHomPrimeDef_7 N₀ (a i).P 𝒬 ∧ mvpolyIdealRingHomDef_9 N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : aux_sym_1752 D C s K) (ψ : W.F ≃+* T.F), optionDef_38 R₀ W ∧ aux_sym_2206.aux_sym_5232 o m ε W ψ ∧ ∀ G : W.AuxNs5052 H N₀ → W.AuxNs5052 H N₀, aux_sym_6522 (G · |>.fin) ∧
      aux_sym_6522 (G · |>.gen) ∧ aux_sym_6522 (G · |>.aux_sym_5928) ∧ aux_sym_6522 (G · |>.aux_sym_4369) ∧ aux_sym_6522 (G · |>.aux_sym_7444) ∧ aux_sym_6522 (G · |>.fr) ∧ aux_sym_6522 (G · |>.aux_sym_8474) ∧ aux_sym_6522 (G · |>.hk) := by
  classical
  have va := aux_lem_21571
  choose δ hδ using fun i => aux_sym_1602 (m.aux_sym_7014 i)
  obtain ⟨c1, c2⟩ := aux_sym_4076 O is li
  have h_step_42461 : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have aux_sym_2578 := fun j => (aux_lem_7351 (a j).toAuxStruct8 (h_step_42461 j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) aux_sym_4014), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (aux_lem_7351 (a j).toAuxStruct8 (h_step_42461 j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, aux_sym_8753⟩ := d1
    obtain ⟨k', u', aux_sym_10939, u4⟩ := aux_sym_4569.aux_decl_100 fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := mvpoly_aeval_eq_lem_2 ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (aux_sym_6157.aux_lem_10103 (m.aux_sym_7014 _)
      fun t x => by simp [fun i => complex_iff_lem_18.1 (m.aux_sym_7014 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (aux_sym_2578 j)
      ⟨k + k', _, mul_mem u1 aux_sym_10939, by rw [pow_add, aux_sym_8753, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q aux_sym_5078 hQ aux_sym_1855 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) aux_sym_4014), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5928 c p
      exact (mvpoly_aeval_eq_lem_78 ε aux_sym_2578 aux_sym_8407 aux_sym_6691 (prod_mem fun _ _ => aux_sym_7081 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b aux_sym_3044 hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have h_step_50989 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have aux_sym_5923 := fun i N aux_sym_3759 (v : d₀ ∣ N) => ring1 (a i).toAuxStruct8 (hδ _) κ hγ aux_sym_3759 (fun q p => h_step_50989 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, aux_sym_10449 (a i).toAuxStruct8 (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (aux_eq_lem_1785 (a i).toAuxStruct8 (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap aux_sym_4014 T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (aux_sym_10007 (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have aux_sym_7481 := fun i N aux_sym_3759 (v : d₀ ∣ N) => aux_decl_45 aux_sym_3759 (aux_sym_5923 i N aux_sym_3759 v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).toAuxStruct245).1
  have aux_sym_10975 := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((aux_sym_5923 i d₀ d0 dvd_rfl).2.1 ((aux_sym_10975 i e).1 ▸ ((a i).P.t e).2)) ((aux_sym_5923 i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => ring_hom_alg_hom_lt_of_derivation_lem (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap aux_sym_4014 T.F), eq_zero_of_derivation_ring_hom_lem_2]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap aux_sym_4014 T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => ring_hom_alg_hom_lt_of_derivation_lem (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (alg_hom_ne_zero_of_intermediate_field_complex_lem K)
    _ _ _ (hx i) (fun e c => eq_zero_of_derivation_ring_hom_lem_2 (algebraMap aux_sym_4014 T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have aux_sym_5436 : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 T.F).comp κ) (a i).t) := fun i =>
    have p := aux_sym_5923 i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (eval_iff_of_ring_hom_subring_lem (((algebraMap aux_sym_4014 T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (aux_sym_10975 i e).1).1 (injective_of_ring_hom_lem_9 (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (aux_sym_10975 i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (aux_sym_5923 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := aux_sym_7481 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact alg_hom_of_localization_lem (B := aux_sym_4990 (aux_sym_10449 (a i).toAuxStruct8 (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (aux_sym_4990 (aux_sym_10449 (a i).toAuxStruct8
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (aux_sym_10975 i e).1)) (exists_of_ring_hom_complex_lem_4 pt (a i) (u0 i))
  clear e1 e2
  have aux_sym_5284 : ∀ (S : Type) [CommRing S], (aux_sym_9261 s.L S).det = ((aux_sym_9261 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := eq_of_ring_hom_subring_lem κ (h_step_50989 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) aux_sym_4014, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set aux_sym_4014) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (aux_sym_5078 i)) (iUnion_subset fun q => this _ (aux_sym_3044 q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have aux_sym_4565 : ∀ (P : MvPolynomial (Fin (C.r 3)) aux_sym_4014) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set aux_sym_4014) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : aux_sym_4014) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => aux_sym_4565 (Q i) i subset_union_left
  choose b' hb' using fun q i => aux_sym_4565 (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set aux_sym_4014)) q).trans subset_union_right)
  choose L ev hL aux_sym_1850 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.aux_sym_1453 _).2 ⟨1, _, _, aux_sym_6157.aux_lem_8148 (g := g⁻¹) (m.aux_sym_7014 (ε.symm l)), T.aux_sym_5277.2, rfl⟩
  choose c hc1 aux_sym_514 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => aux_sym_5923 i N₀ n0 v1
  let h_step_16710 : T.G → T.F ≃ₐ[aux_sym_4014] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap aux_sym_4014 T.F q) = _ from alg_hom_eq_lem_115 q, aux_eq_lem_9955]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, aux_surjective_lem_18 va (hπ g)⟩
  let W : aux_sym_1752 D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => h_step_16710 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap aux_sym_4014 T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => aux_sym_4990 (aux_sym_10449 (a i).toAuxStruct8 (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => aux_sym_81 _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have aux_sym_6690 := leftInverse_invFun o.inj.1
  have aux_sym_5312 : ∀ x f z, W.aux_sym_9184 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1.symm
    exact (and_iff_right (aux_mem_lem_2199 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ aux_lem_119 t⁻¹ h, aux_lem_119 t⟩))
  have aux_sym_7014 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, aux_sym_6690]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [aux_sym_7014, aux_sym_7014, div_div_div_cancel_right₀ (aux_ne_zero_lem_883 T.aux_sym_5277.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.aux_sym_7014 _), pow_one]))
  have aux_sym_6602 : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have aux_sym_4892 : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← aux_sym_1855]; simp [W, hQ', mul_left_comm]
  have aux_sym_1808 : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (aux_sym_6602 _ _).trans (by
    rw [aux_sym_4892, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => aux_lem_31101 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (aux_sym_5312 x f _).1 ⟨aux_mem_lem_2199 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((aux_sym_5312 x f _).2 (aux_lem_360
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((aux_sym_5312 x _ _).2 (aux_sym_2845 ⊥ x q)).2.1⟩
  have aux_sym_2072 : ∀ i x (e : W.S i →+* ℂ), W.aux_sym_3628 (o.pr x) e → (a i).aux_sym_6738 x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => eq_of_complex_lem_459 (aux_lem_360 (p.2 f)) ((aux_sym_5312 x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => aux_lem_25281 (aux_sym_10449 (a i).toAuxStruct8 (δ ((a i).I 0)) (κ ∘ γ)) n0
  have aux_sym_1323 : ∀ i, (W.P i).AuxNs149 := fun i => aux_lem_5173 (a i).ok.1 (fun e f => Subtype.ext ((aux_sym_10975 i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have aux_sym_1492 : ∀ i, aux_sym_3254 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((aux_sym_5284 _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have aux_sym_4257 : ∀ i, aux_sym_2206.aux_sym_10607 (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := aux_sym_7481 i N₀ n0 v1
    exact alg_hom_of_localization_lem (B' := aux_sym_4990 (aux_sym_10449 (a i).toAuxStruct8 (δ ((a i).I 0)) (κ ∘ γ)) N₀) aux_sym_5719 (st i).1
  have aux_sym_9620 : aux_sym_2206.aux_sym_5232 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, alg_hom_eq_lem_115, aux_sym_5312,
    fun g f => (congrArg (fun g => T.φ (π g f)) (aux_sym_6690 g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (aux_sym_6690 g)).trans (by rw [hζ, div_mul_cancel₀ _ (aux_ne_zero_lem_883 T.aux_sym_5277.1)])⟩
  have aux_sym_4065 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.aux_sym_7014 _)).trans (by rw [pow_one])
  have aux_sym_3922 : optionDef_38 R₀ W := ⟨h_step_2713, ξ, h_step_32192, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (aux_sym_10975 i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (alg_hom_eq_lem_115 _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    aux_lem_26132 _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := aux_sym_7481 i N₀ n0 v1
      have := aux_sym_7980 i
      exact AuxNs5027.aux_sym_10752 R₀ N₀ s _ _ (aux_sym_4990 (aux_sym_10449 (a i).toAuxStruct8 (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((aux_sym_10975 i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, aux_sym_3922, aux_sym_9620, fun _ =>
    ⟨⟨aux_sym_4889, h_step_53987, n0, fun f q e => congrArg (algebraMap aux_sym_4014 T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, aux_sym_4065 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨aux_sym_4257 i, aux_sym_1323 i, aux_sym_1492 i, fun _ _ => rfl, fun κ' h => eval_of_ring_hom_lem_4 κ' (aux_sym_4257 i)
        ((eval_iff_of_ring_hom_subring_lem κ' _ h fun e => (aux_sym_10975 i e).1).2 (aux_sym_5436 i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h aux_sym_7481 aux_sym_6643 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [aux_sym_1808, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (aux_lem_23215 n0 _ _ a₀)
  · rw [aux_sym_1808]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (aux_ne_zero_lem_883 (u0 i)) (pow_ne_zero _ (aux_ne_zero_lem_883 ((aux_sym_8648.aux_lem_7351 (a i).toAuxStruct8).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [aux_sym_6602, map_mul, aux_sym_4892, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, aux_sym_838, aux_sym_2364⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, iff_of_ring_hom_lem_18.2 (p2 ▸ aux_lem_110 h2 ψ), aux_sym_838, aux_sym_2364⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, aux_sym_2616, -⟩ := (a i).fr x _ (aux_sym_2072 i x e h)
    refine ⟨f1.imp fun _ => iff_of_ring_hom_lem_18.2, fun g q => (f2 g (iff_of_ring_hom_lem_18.1 q).1).imp_right (· (iff_of_ring_hom_lem_18.1 q)), fun β q => ?_⟩
    have t : ∀ (β : aux_sym_5527 D.n) y, AuxNs6498.aux_sym_79 (D := D) (D' := D) (AuxNs6498.aux_sym_3395 β.1) y = aux_sym_47 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.aux_sym_5807 3, D.Hom D (AuxNs6498.aux_sym_3395 β.1) := fun β q => ⟨aux_sym_6671.L.aux_eq_lem_13218 (aux_sym_298.aux_sym_9507.aux_lem_7335 q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (aux_sym_10665.P.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (aux_sym_6671.L.aux_eq_lem_10532 β).2, (aux_sym_6671.L.aux_eq_lem_10532 β).1, by simp⟩
    have := aux_sym_2616 g ((h_step_12675.aux_sym_5807 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).aux_sym_8474 x w (aux_sym_2072 i x _ h).1 aux_sym_7481 aux_sym_6643
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.aux_sym_3628 (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨aux_mem_lem_2199 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, aux_sym_838⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      eq_of_complex_lem_459 ((aux_sym_2072 i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (aux_sym_7481.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (aux_sym_838 u v).congr_deriv
      (congrArg (fun M : aux_sym_5046 s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          eq_of_complex_lem_459 ((aux_sym_5312 _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (aux_sym_2845 ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = h_step_16710 g from congrArg h_step_16710 (aux_sym_6690 g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (aux_sym_6690 g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (h_step_16710 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).aux_sym_4638, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (h_step_16710 g).symm ((a i).d e (h_step_16710 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (h_step_16710 g).symm ((a i).d e (h_step_16710 g z))) (aux_sym_10975 i' t).1) ((h_step_16710 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (aux_sym_514 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (aux_sym_5312 _ _ _).2 (h.1 u v), h.2⟩

open aux_sym_5021 (up aux_sym_4613 aux_sym_8675 aux_sym_3013 aux_le_lem_6280 aux_sym_2284 aux_le_lem_3384 det_lem_22 aux_lem_4616 aux_sym_6691) in
theorem aux_lem_14338 {F : ℕ → ℕ} (g : aux_sym_4729.AuxStruct114 F) (pt : auxDef_2992) (vb : algHomOptionSumDef F) (aux_sym_1319 : auxDef_1620 F) (aux_sym_783 : localizationAlgHomDef_7 F) (sl : complexDef_115 F) : ringHomPrimeDef (aux_sym_8270 F) :=
    fun T D o C₀ m h_step_12675 C ε R s l H ν 𝒬 E₀ is li aux_sym_10448 sh aux_sym_3597 al => by
  classical
  have b : aux_sym_6058 R := aux_sym_10448.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, aux_sym_10007, el, cl, aux_sym_1303⟩ := aux_sym_1319 (F R) (aux_sym_8675 g b)
  have h_step_53987 : C.ζ 3 ∈ M.aux_sym_10787 (F R) := IntermediateField.subset_adjoin _ _ (AuxNs924.aux_sym_8505 al (aux_sym_4613 g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, aux_sym_7858⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, aux_sym_755⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, aux_sym_6595⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := aux_sym_4613 g R
  have aux_sym_1247 := (aux_sym_4613 g _).trans_eq e2
  have aux_sym_2187 := (aux_sym_4613 g _).trans_eq aux_sym_7858
  have aux_sym_3490 := (aux_sym_4613 g _).trans_eq aux_sym_755
  have aux_sym_10256 := (aux_sym_4613 g _).trans_eq aux_sym_6595
  have aux_sym_6523 : R₅.factorial ≤ F R₅ := (AuxNs924.aux_lem_14268 _).trans (aux_le_lem_6280 g (b.trans (by omega)) (k := 1))
  have aux_sym_2344 : F (F R₅) ≤ aux_sym_8270 F R := by rw [← aux_sym_6595, ← aux_sym_755, ← aux_sym_7858, ← e2]; exact aux_sym_5021.up g R 7 99
  have h_step_23250 := aux_sym_4613 g R₅
  have aux_sym_5791 := aux_sym_4613 g (F R₅)
  have aux_sym_5284 : |(aux_sym_9261 s.L ℤ).det| ≤ R₄ := by
    rw [← aux_sym_755, ← aux_sym_7858, ← e2]
    exact aux_le_lem_3384 (det_lem_22 g (aux_sym_3013 g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (aux_sym_5021.up g R 0 3)) (aux_lem_4616 g ⟨b, sh.sz.1⟩))
  have aux_sym_5270 := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (aux_sym_9261 s.L ℤ)).trans_ne (sh.aux_sym_8325.1 ▸ sh.aux_sym_8325.2.1.aux_sym_9261)))
  have h_step_27774 : 2 ≤ R := aux_sym_6691 b
  rw [e2] at d1 aux_sym_10007 el aux_sym_1303
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have aux_sym_4889 : FiniteDimensional ℚ (M.aux_sym_10787 (F R)) := (congrArg (fun E : aux_sym_2206.aux_sym_6424 => FiniteDimensional ℚ E) aux_sym_10007.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.aux_sym_10787 (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.aux_sym_10787 (F R)) →+* aux_sym_4014, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.aux_sym_10787 (F R)))).toRingHom, fun _ => rfl⟩
  have h_step_13400 : algebraMap aux_sym_4014 ℂ ∘ ![j ξ, (d₀ : aux_sym_4014)⁻¹] = ![((ξ : (M.aux_sym_10787 (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap aux_sym_4014 ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have aux_sym_1275 : ∀ z : aux_sym_4014, aux_sym_1701 (F R) z → aux_sym_10005 R₂ ![j ξ, (d₀ : aux_sym_4014)⁻¹] z := fun z h =>
    aux_lem_3344 (algebraMap aux_sym_4014 ℂ) (RingHom.injective _) (by rw [h_step_13400]; exact el _ (aux_sym_2284 _ h))
  obtain ⟨r, a, -, hk, aux_sym_5928, pd⟩ := vb T D o C₀ m h_step_12675 R s l H ν 𝒬 E₀ R₂ _ aux_sym_10448 sh aux_sym_3597 aux_sym_1247 (Fin.forall_fin_two.2
    ⟨aux_sym_2284 (j.comp (algebraMap (𝓞 (M.aux_sym_10787 (F R))) (M.aux_sym_10787 (F R)))) aux_sym_10007.1, AuxNs924.aux_lem_4805 (by
      simpa using AuxNs924.aux_lem_17504 (K := aux_sym_4014) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) aux_sym_1275
  choose cs ρ pd r1 r2 using pd
  rw [aux_sym_7858] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := aux_sym_216 pt h_step_12675 is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) aux_sym_4889 j hj h_step_53987
    (N' := R₄.factorial) (R₀ := aux_sym_8270 F R) (ϑ := ![j ξ, (d₀ : aux_sym_4014)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial aux_sym_5270 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_5284)).trans aux_sym_10256))
    (Nat.factorial_dvd_factorial aux_sym_10256) rfl rfl (fun i => cs _) rfl (fun c => aux_lem_4905 (algebraMap aux_sym_4014 ℂ) (RingHom.injective _) (by
      rw [h_step_13400, show algebraMap aux_sym_4014 ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5928 c p
      exact ⟨k, fun j => b (e j), fun j => aux_mem_lem_2394 (fun z h => aux_sym_7224 (aux_sym_1275 z h)) (aux_sym_8407 _), aux_sym_6691.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (aux_sym_10448.2.1.1.2.2.2.2.1.trans (by omega)) ⟨AuxNs924.aux_sym_8505 aux_sym_10007.1 (by omega), aux_sym_10007.2⟩ (fun i => AuxNs5027.aux_sym_211 (pd _).1) fun i N aux_sym_3759 aux_sym_3994 iso => by
      have e1 := aux_sym_783 R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) aux_sym_3759 aux_sym_3994
      rw [aux_sym_755] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (aux_lem_16168 aux_sym_3490 (pd _).1) s l H ν 𝒬 _ (aux_lem_22512 (by omega) sh) (a (e i)).ok.1
        (aux_lem_25691 aux_sym_3490 (pd _)) iso e1 _ R₅.factorial_pos (by rw [aux_sym_6595])
      exact ⟨e1, this.1, aux_lem_21924 ((g.mono aux_sym_6523).trans aux_sym_2344) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => aux_sym_1303 p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end aux_sym_6671.aux_sym_7961.aux_sym_8648.N
