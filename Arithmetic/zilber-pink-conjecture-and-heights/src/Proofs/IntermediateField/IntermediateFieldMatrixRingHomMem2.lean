import Proofs.MvPolynomial.MvpolyMatrixRingHomMem3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9015
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_10576)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : aux_sym_3583 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
section
include A
theorem aux_mem_lem_1219 (n : W.ζ 1 i = 0) (h : b ∈ W.aux_sym_5530 (W.Z V.toSubring i)) : b ∈ aux_sym_2206.aux_sym_2745 W.F V.toSubring := by
  have : IsAlgClosed aux_sym_4014 := IsAlgClosure.isAlgClosed ℚ
  replace h := aux_le_lem_8333 (aux_sym_3820 le_rfl fun l => by rw [aux_sym_1752.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := aux_sym_4014) (K := integralClosure aux_sym_4014 W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure aux_sym_4014 W.F) b (aux_lem_3233 (S' := (integralClosure aux_sym_4014 W.F).toSubring) (aux_le_lem_7038 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact aux_sym_2206.aux_sym_3826 ((A.aux_lem_23390 k c).int (S := aux_sym_2206.aux_sym_2745 _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.aux_lem_23390 k c'⟩) h)
theorem aux_ne_zero_lem_565 (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.aux_lem_22957 k z i).aux_sym_82 (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [aux_sym_1752.f, inv_div]; exact h l))).1
variable (t : aux_sym_5232 o m ε W ψ) (aux_sym_3798 : auxDef_4049)
include t aux_sym_3798
theorem aux_lem_22009 {d} (h : ∀ g, aux_sym_10430 D D d (o.mat g) → m.AuxNs199 V m g) (α) (k : aux_sym_10430 D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.aux_sym_5530 (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (aux_sym_3798 D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [aux_eq_lem_28]; exact m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 _ _)),
    aux_lem_8148 (m.aux_sym_7014 (ε.symm r)), by rw [pow_one]; exact aux_sym_10745 t n g r⟩
theorem aux_sym_2804 (aux_sym_1573 : AuxNs64.AuxStruct77 m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := aux_sym_2206.aux_sym_2745 _ _) (aux_mem_lem_1219 A n h.2)
  have d := aux_sym_3798 D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ aux_lem_7786 t.is.1.aux_sym_5807).1 h
  obtain ⟨-, _, _, _, -, g⟩ := aux_sym_1573
  exact d.1.2 ⟨j, f, g.aux_decl_130 (m.aux_sym_7997.1 a).1 (m.aux_sym_7997.1 a).2, e⟩
theorem aux_sym_8025 (aux_sym_8261 : AuxNs64.aux_sym_2654) (aux_sym_1573 : AuxNs64.AuxStruct77 m V p) {σ u Φ Ψ} (lv : AuxNs1460 M) (L : aux_sym_7922.AuxNs5727 (D' := D) o 1 M B) (q : m.AuxNs34 B) (aux_sym_2634 : σ (C.ζ 3) = C.ζ 3)
    (mk : C.AuxNs1714 σ y y' u) (cg : aux_sym_2711 (3 * M) (u (3 * M)) 1) (aux_sym_493 : T.AuxNs6449 σ Φ) (mv : ∀ x x' w, C.AuxNs1714 σ (aux_sym_7922.aux_sym_283 o 1 x) (aux_sym_7922.aux_sym_283 o 1 x') w →
      aux_sym_2711 (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.aux_sym_8306 σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.AuxNs417 V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.aux_sym_3628 V x) (act : W.AuxStruct247 σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := aux_mem_lem_1219 A n hb.2
    have hf := m.aux_le_lem_1756 q.le (m.aux_sym_3826 a)
    obtain ⟨k, g, hg, e, -⟩ := aux_eq_lem_6013 aux_sym_8261 aux_sym_1573 (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.aux_le_lem_7838 lv.2 (le_sup_left (a := aux_sym_2206.aux_sym_2745 _ _) ⟨(aux_sym_273 σ c - c) ^ k / p, ?_, by
      rw [act.cs c (aux_sym_273 σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, aux_sym_493.1, AlgHom.commutes] at e
    change algebraMap aux_sym_4014 ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap aux_sym_4014 ℂ (aux_sym_273 σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 aux_sym_1573.1.ne_zero)]
    exact m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 pt.1) (m.aux_sym_7997.1 hg).2
  have aux_sym_7769 := fun b => (aux_sym_3798 D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (aux_sym_7769 b).1 hb
  have d' := aux_sym_493.2.1 j f d
  obtain ⟨b', e'⟩ := eq_of_ring_hom_lem_389 ψ ((aux_lem_10239 t).1 n) d'
  have aux_sym_5988 : AuxNs1460 (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have aux_sym_4629 := (act.lv _ aux_sym_5988 b').2 ((act.lv _ aux_sym_5988 b').1.1 (aux_le_lem_1040 (dvd_mul_left _ _) ((aux_sym_7769 _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := aux_ne_zero_lem_565 A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.aux_sym_208
    obtain ⟨y', w, mk', aux_sym_4323⟩ := aux_exists_lem_121 mk aux_sym_5988.1 aux_sym_5988.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := aux_sym_378 t x₁
    obtain ⟨c₂, n₂, h₂⟩ := aux_sym_378 t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [aux_sym_4673, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (aux_iff_lem_1296 t x₁).2 k
    have := aux_sym_1686 t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [aux_lem_21797, aux_lem_21797, eq_of_complex_lem_887]) (aux_lem_30736 aux_sym_4323 cg) hz f (m.aux_sym_7997.1 hf).1, hz, eq_of_complex_lem_887, ← map_pow, ← map_div₀,
      (aux_sym_1686 t d e k).aux_lem_361 a] at this
    exact this.aux_lem_361 (aux_sym_4629 _ _ _ _ mk' aux_sym_4323 a')
  obtain ⟨k, g, hg, r, dg⟩ := aux_eq_lem_6013 aux_sym_8261 aux_sym_1573 (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (aux_sym_7769 _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 aux_sym_1573.1.ne_zero)]
end

theorem aux_sym_5926 (aux_sym_3437 : aux_sym_7922.auxDef_5076) (aux_sym_939 : aux_sym_7922.auxDef_3080) (star : aux_sym_7922.auxDef_13006) (aux_sym_1028 : aux_sym_7922.primeComplexDef_21) (aux_sym_4002 : aux_sym_7922.complexDef_179) (aux_sym_8261 : AuxNs64.aux_sym_2654) (aux_sym_5387 : aux_sym_3000.coprimeDef_26) (aux_sym_9281 : aux_sym_3000.AuxNs3633)
    (aux_sym_1168 : aux_sym_3000.aux_sym_10087) (off : auxDef_3800) (aux_sym_3798 : auxDef_4049) (a1 : AuxNs76) (a2 : aux_sym_10) (a3 : aux_sym_8971) (aux_sym_6135 : aux_sym_8648) (aux_sym_2620 : aux_sym_67.complexSumDef_27) (S : aux_sym_10109) (all : auxDef_8567 S) : aux_sym_9571 S := by
  intro D 𝔱 T o m x aux_sym_7269 is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, aux_sym_1573⟩ := aux_sym_3437 T m o.can.1
  obtain ⟨N₂, aux_sym_6544, aux_sym_4428⟩ := aux_sym_5387 D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, aux_sym_1186, al⟩ := all D D
  obtain ⟨N₄, aux_sym_9071, up⟩ := aux_sym_10815 m x
  obtain ⟨K₂, h_step_13498, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, h_step_5098, aux_sym_3081⟩ := aux_sym_9281 D (S.C D) _ 3 (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 three_pos dvd_rfl
  obtain ⟨ζ, az, aux_sym_4002⟩ := aux_sym_4002 T D D o 1 _ m ⟨1, aux_lem_5485⟩ is
  obtain ⟨aux_sym_2985, h_step_43651, aux_sym_6603, aux_sym_647⟩ : ∃ aux_sym_2985 : aux_sym_6424, FiniteDimensional ℚ aux_sym_2985 ∧ ζ ∈ aux_sym_2985 ∧ m.AuxNs243 aux_sym_2985 x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, aux_sym_3308, le, t, un, aux_sym_6135⟩ := aux_sym_6135 T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ aux_sym_2985))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203⟩ := aux_sym_6135 id
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712, aux_sym_8560, aux_sym_2047, aux_sym_3262⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.AuxNs5052 H N₀ := ⟨f1, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712, aux_sym_8560, aux_sym_2047, h1, h3, f2, aux_sym_2616, h2, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203⟩
  clear f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 aux_sym_2362 aux_sym_6272 aux_sym_1203 g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421 aux_sym_9160 aux_sym_712 aux_sym_8560 aux_sym_2047 h1 h2 h3 aux_sym_6135
  have b := aux_sym_1028 T D D o 1 _ m ⟨1, aux_lem_5485⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans aux_sym_3308) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have aux_sym_2187 : ∀ d, 0 < d → AuxNs1460 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans aux_sym_3308, le.1.1, A, fun p hp n v d hd => ?_, aux_sym_3262, fun p hp n v r m₀ δ aux_sym_10943 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, aux_sym_838, aux_sym_2364⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (aux_sym_2187 d hd.1).1 (aux_sym_2187 d hd.1).2
    exact ⟨a3 _ _ B (aux_sym_2187 d hd.1) (eq_of_prime_lem_116 hp v.lt n) L (aux_sym_939 T m _ p (aux_sym_1573 p hp p1 _ v.lt) B q (u p hp ⟨(aux_sym_2187 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      aux_lem_22009 A t aux_sym_3798 fun g k => (aux_sym_4428 p hp p2 _ v.lt v.lt (al p hp aux_sym_838 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have aux_sym_7726 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have aux_sym_10146 := (hp.coprime_iff_not_dvd.2 aux_sym_7726).symm
  have aux_sym_4369 : ∀ (M : ℕ) B, M.Coprime p → aux_sym_7922.AuxNs5727 (D' := D) o 1 M B → m.AuxNs34 B → m.aux_sym_9612 v.V B := fun M B c L q =>
    aux_sym_10943.aux_sym_1171.aux_sym_4369 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, AuxNs1460 M → M.Coprime p → W.aux_sym_9612 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (eq_of_prime_lem_116 hp v.lt n) L (aux_sym_4369 M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (lt_of_prime_complex_lem hp v.lt k (aux_sym_10943.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim aux_sym_7726 n, aux_sym_10943.aux_sym_8218.1, pr⟩, et', fun d c => ⟨et' _ (aux_sym_2187 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (aux_sym_10146.mul_left (c.pow_left 2)), aux_lem_22009 A t aux_sym_3798 fun g => aux_sym_10943.aux_sym_1171.iso d g c⟩, aux_sym_2804 A t aux_sym_3798 aux_sym_10943.aux_sym_1171.aux_sym_1573,
    (al p hp aux_sym_838 v).2.1, aux_sym_2759 t aux_sym_1028 aux_sym_3798 A v, aux_sym_3268 t aux_sym_1028 aux_sym_3798 A aux_sym_2620 aux_sym_10943.aux_sym_1171.aux_sym_1573 (up p hp aux_sym_2364 _ v.lt) aux_sym_4369, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' aux_sym_10943.aux_sym_8218.1, fun b _ => aux_sym_81 aux_sym_10943.aux_sym_8218.2 b⟩
  have := A.fin.1
  have fx := eq_of_intermediate_field_ring_hom_lem_4 hp.ne_zero aux_sym_10943.aux_sym_8218.1 pr i
  obtain ⟨aux_sym_2634, ⟨u, mk⟩, -⟩ := aux_sym_3081 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := aux_sym_10943.aux_sym_1171.aux_sym_1028
  have cg : ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1 := fun M c => ((aux_sym_10943.aux_sym_9828.aux_sym_8097 M 0 c).2.1 aux_sym_4014 σ _ u (fun i i' => by
    simpa only [aux_lem_21797] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (aux_sym_7285 t aux_sym_1028 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, aux_sym_493, aux_sym_403, co, mv⟩ := aux_sym_4002 σ _ _ u M B (fx _ (le.2.2 aux_sym_6603)) mk lv.1 L q (cg _ (aux_sym_10146.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => aux_sym_8025 A t aux_sym_3798 aux_sym_8261 aux_sym_10943.aux_sym_1171.aux_sym_1573 lv L q aux_sym_2634 mk (cg _ (aux_sym_10146.mul_left c)) aux_sym_493 mv (fun f h =>
    (star T m _ p aux_sym_10943.aux_sym_1171.aux_sym_1573 B σ Φ x q (aux_sym_4369 M B c L q) aux_sym_493 (fun a k h => i a h k) aux_sym_403 co pt rat (mv x x u (by rwa [aux_lem_21797])
      (cg _ (aux_sym_10146.mul_left c)) fun k => (fx _ (le.2.2 (aux_sym_647 k))).symm) f h).imp_right And.left) pt act⟩

end aux_sym_6671.aux_sym_2206.aux_sym_9015
