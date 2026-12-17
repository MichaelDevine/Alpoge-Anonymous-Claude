import Proofs.Derivation.DerivationPolyLinIndepLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open MvPowerSeries IsLocalRing aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6570 (aux_sym_10649)

theorem eq_of_ring_hom_lem_22 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem aux_sym_8022 {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_mvpoly_ideal_lem_2 (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : aux_sym_5908 T} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}
theorem aux_lem_10966 {σ : Type} (F : MvPowerSeries σ V) : aux_sym_10453 V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (aux_sym_8780 ⟨_, F, rfl⟩).trans (by rw [aux_eq_lem_11308])
theorem mvpoly_of_complex_lem_2 {σ : Type} {F : MvPowerSeries σ ℂ} (h : aux_sym_4592 V F) (i : σ) : aux_sym_4592 V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem aux_lem_18898 {σ : Type} : aux_sym_10453 V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem complex_lem_231 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : aux_sym_10453 V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def aux_sym_6401 (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | aux_sym_4592 V F ∧ ∀ b, aux_sym_10453 V (pderiv b F)}
  mul_mem' a b := ⟨aux_lem_2365 a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact aux_lem_6893 (by rw [mul_comm]; exact aux_lem_2140 (b.2 i) a.1) (by rw [mul_comm]; exact aux_lem_2140 (a.2 i) b.1)⟩
  one_mem' := ⟨aux_iff_lem_1414.2 (one_mem _), fun i => by simpa using aux_lem_18898⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact aux_lem_6893 (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨aux_iff_lem_1414.2 (zero_mem _), fun i => by simpa using aux_lem_18898⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using aux_lem_27073 aux_lem_18898 (a.2 i)⟩
theorem mem_of_complex_lem_74 {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ aux_sym_6401 V σ := ⟨complex_lem_29 h, fun i => by simpa using aux_lem_18898⟩
theorem mem_of_complex_lem_179 {σ : Type} {F : MvPowerSeries σ ℂ} (h : aux_sym_10453 V F) : F ∈ aux_sym_6401 V σ := ⟨aux_lem_32659 h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem mem_of_complex_lem_116 {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : aux_sym_4592 V F) : F ^ p ∈ aux_sym_6401 V σ :=
  ⟨aux_iff_lem_1414.2 (pow_mem (aux_iff_lem_1414.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact aux_lem_2140 (complex_lem_231 l) (aux_lem_2365 (aux_iff_lem_1414.2 (pow_mem (aux_iff_lem_1414.1 h) _)) (mvpoly_of_complex_lem_2 h i))⟩
theorem aux_lt_lem_1282 (G : AuxStruct77 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.aux_sym_4978.1
theorem aux_decl_63 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.aux_mem_lem_930 (K := ⊤) c.1.1
  simp only [aux_sym_260, map_mul (T.ev x)] at u
  exact (aux_lem_9223 (c.1.1 _) (e _ (aux_mem_lem_31 G I)) (aux_lem_9223 (e _ (m.aux_mem_lem_1651 V a)) (mul_mem (c.1.1 _) (e _ (aux_mem_lem_31 G I))) u).2).1
def aux_sym_6281 (I : aux_sym_6119 m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem sum_mem_lem_11 (a : Fin T.n → Fin p) : aux_sym_6281 I a ∈ m.A V ⊤ ∧ T.aux_sym_235 (∑ _ : Fin T.n, p) (aux_sym_6281 I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.aux_mem_lem_1810 V _) _) (pow_mem (m.aux_mem_lem_1810 V _) _), prod_mem_of_finset_lem_25 _ fun b _ => by
    simpa using aux_lem_10103 (aux_lem_20373 (I 0) (p - a b)) (aux_lem_20373 (I b.succ) (a b))⟩
theorem of_complex_sum_lem_2 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (F : (Fin T.n → Fin p) → AuxNs30 T ℂ) (h : ∀ a, F a ∈ aux_sym_6401 V _)
    (e : aux_sym_10453 V (∑ a, F a * τ (aux_sym_6281 I a))) (a) : aux_sym_10453 V (F a) := by
  have := aux_lem_21176 G.1 (aux_lt_lem_1282 G)
  choose F' r using fun a => aux_iff_lem_1414.1 (h a).1
  let t : Fin (T.n + 1) → AuxNs30 T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (aux_lem_10966 (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [aux_sym_6281, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := aux_sym_2109 p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, eq_of_ring_hom_lem_22, (aux_lem_10966 (pderiv _ _)).1 (by rw [← eq_of_ring_hom_lem_22, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, aux_lem_10966]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((aux_iff_lem_1633 ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (aux_decl_63 G c)

variable (m V p) in
def AuxNs2423 (Φ : aux_sym_5908 T) (w : ValuationSubring T.Ω) : Prop := m.AuxNs417 V w ∧ m.AuxNs417 V (aux_sym_6869 Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.aux_sym_235 d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.aux_sym_235 k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.aux_sym_251 V ⊤
variable (p Φ) in
abbrev aux_decl_314 (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure aux_sym_2950 (Φ : aux_sym_5908 T) (w : ValuationSubring T.Ω) : Prop where
  aux_sym_7356 : m.AuxNs417 V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (aux_decl_314 p Φ i l)) < 1
variable (m V A w) in
def AuxNs998 : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.aux_sym_235 j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem aux_iff_lem_1353 : T.ι f ∈ aux_sym_6869 Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (aux_eq_lem_9955 _ f))
theorem aux_iff_lem_1143 : (aux_sym_6869 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (AuxNs462.T.comap_iff_of_ring_hom_lem_10 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (aux_eq_lem_9955 _ f)))
theorem aux_lem_16829 (u : m.AuxNs417 V w) (a : γ ∈ m.Γ) : m.AuxNs417 V (aux_sym_6869 (T.ρ γ) w) := u.aux_sym_254 a
theorem aux_mem_lem_2463 (b : aux_sym_5800 s g Φ) (i l : m.κ) : T.aux_sym_235 (1 + p) (aux_decl_314 p Φ i l) ∧ aux_decl_314 p Φ i l ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ) :=
  have z := fun i => aux_mem_lem_466 (H := m.Γ) (A := m.Γ ⊓ aux_sym_4629 g m.Γ) inf_le_left (m.aux_sym_961 i)
  ⟨aux_lem_32235 (aux_lem_10103 ((aux_lem_25852 b).2 (m.aux_sym_7014 i)) (aux_lem_20373 l p)) (aux_lem_10103 ((aux_lem_25852 b).2 (m.aux_sym_7014 l)) (aux_lem_20373 i p)), (aux_sym_4831 _).sub_mem
    ((aux_sym_4831 _).mul_mem (aux_sym_10978 b (m.aux_sym_961 i)) ((aux_sym_4831 _).pow_mem (z l) p)) ((aux_sym_4831 _).mul_mem (aux_sym_10978 b (m.aux_sym_961 l)) ((aux_sym_4831 _).pow_mem (z i) p))⟩
theorem aux_sym_2275 (u : m.AuxNs417 V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (aux_sym_5491 m V i)).1
theorem aux_eq_lem_9173 (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.aux_eq_lem_5128 u
  exact (aux_sym_6412.aux_decl_429 k).imp fun i => (aux_sym_6412.iff_of_ring_hom_lem_8 T.ι w (aux_sym_2275 u) c).1 e i
theorem aux_sym_2950.aux_sym_10895 (F : aux_sym_2950 m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (aux_lem_9223 (F.mem l) (pow_mem (aux_sym_2275 F.aux_sym_7356 i) p) (aux_sym_3679 (by simp [e, h]) this)).1
theorem aux_sym_2950.aux_sym_7235 (F : aux_sym_2950 m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.aux_sym_4136 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.aux_sym_7356.aux_sym_2745 c).2 a) F.mem
theorem aux_sym_2950.aux_sym_374 (ge : aux_sym_8992) (aux_sym_9412 : auxDef_3965) (G : AuxStruct77 m V p) (b : aux_sym_5800 s g Φ) (F : aux_sym_2950 m V p Φ w) : AuxNs2423 m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.aux_sym_3628 V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.aux_sym_4076
  obtain ⟨I, τ, c⟩ := (aux_sym_9412 T m V p G x).1 k
  replace aux_sym_9412 := (aux_sym_9412 T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.aux_sym_7356.aux_sym_303 (a := aux_sym_5491 m V _) fun h => (aux_sym_6412.aux_lem_33271 k.1 h).ne (aux_decl_63 G c)
  have u1 := F.aux_sym_10895 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have aux_sym_8753 : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := aux_sym_8248 (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.aux_sym_235 j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (eq_of_ring_hom_lem_186 _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (aux_iff_lem_1376.1 u1).1
    rw [← aux_eq_lem_12579 u1, d 1 _ (m.aux_sym_7014 i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have h_step_49700 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.aux_sym_4136 (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (alg_hom_lem_50 c)]; exact mul_mem (pow_mem (aux_mem_lem_317 aux_sym_8753) 0) (F.aux_sym_7235 _ (m.aux_sym_3826 a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.aux_sym_7014 i)]; exact mul_mem (pow_mem (aux_mem_lem_317 aux_sym_8753) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have aux_sym_6612 : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => aux_iff_lem_1633 _
  have r1 : ∀ a a', r ψ h_step_49700 a = r T.ι (fun a h => (F.aux_sym_7356 ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (aux_iff_lem_1633 _))
  have sp : m.aux_sym_251 V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.aux_sym_7235) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (aux_sym_6612 _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.aux_sym_7356.alg_hom_complex_iff_lem_2 e).2 l)
  have gb : m.AuxNs417 V (aux_sym_6869 Φ w) := fun a => ⟨aux_iff_lem_1353.2 (F.aux_sym_7235 a a.2), aux_iff_lem_1143.trans ((aux_sym_6612 _ F.aux_sym_7235 a).symm.trans ⟨ge T m V p G _ _ (aux_sym_5491 m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((aux_sym_6401 V _).comap ((τ : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.aux_sym_7356 ⟨a, h⟩).1)).comap (r ψ h_step_49700)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.aux_sym_4136 (fun e a => ⟨⟨_, m.aux_sym_3826 a⟩, ⟨⟨_, m.aux_sym_3826 a⟩, show τ (algebraMap _ _ e) ∈ aux_sym_6401 V _ by
      rw [AlgHom.commutes]; exact mem_of_complex_lem_74 a, ((r1 _ _).2 (by simp [d 0 _ (alg_hom_lem_50 e)])).symm⟩, rfl⟩) fun i => ⟨aux_sym_5491 m V i, ⟨aux_sym_5491 m V i ^ p,
        show τ (m.z i ^ p) ∈ aux_sym_6401 V _ by rw [map_pow]; exact mem_of_complex_lem_116 (aux_lt_lem_1282 G) (aux_sym_9412 (aux_sym_5491 m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.aux_sym_7356, gb, _, aux_sym_6281 I, sum_mem_lem_11, fun j a h e i => (gb _).2.1 (aux_iff_lem_1143.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ aux_sym_6401 V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have aux_sym_10939 : w.valuation (ν ^ j) = 1 := by simp [aux_sym_8753]
    have := of_complex_sum_lem_2 G c _ a1 (by
      have := (aux_sym_9412 _).2.2 ((F.aux_sym_7356 (∑ i, a' i * ⟨_, (sum_mem_lem_11 (I := I) i).1⟩)).2.1 (by
        rw [← aux_eq_lem_12579 aux_sym_10939] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.aux_sym_7356 ⟨_, (sum_mem_lem_11 (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← aux_eq_lem_12579 aux_sym_10939, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.aux_sym_7356 _).2.2 ((aux_sym_9412 _).2.1 this))
  have := Fact.mk G.1
  have := aux_lem_21176 G.1 (show w.valuation p < 1 by simpa using (F.aux_sym_7356.alg_hom_complex_iff_lem_2 p).2 (by simpa using aux_lt_lem_1282 G))
  have := aux_lem_21176 G.1 (aux_lt_lem_1282 G)
  set a := MvPolynomial.aeval (aux_sym_5491 m V ∘ I) P with ha
  have e : r ψ h_step_49700 a = 0 := (aux_sym_6612 _ _ a).2 (lt_of_ring_hom_lem_2 ψ fun k => by
    rw [d k _ (coeff_lem_24 _ k), ← aux_eq_lem_15802 b]
    exact aux_sym_6681 (pow_mem (aux_mem_lem_317 aux_sym_8753) k) (aux_lt_lem_1097 (f := Φ a.1) G F.aux_sym_7356 (fun k => by rw [aux_eq_lem_15802 b]; exact F.aux_sym_7235 _ (m.coeff_mem_lem_2 a.2 k)) ((aux_sym_6612 _ F.aux_sym_7235 a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ h_step_49700).comp (MvPolynomial.aeval (aux_sym_5491 m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.aux_sym_7356 ⟨a, h⟩).1).comp (MvPolynomial.aeval (aux_sym_5491 m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (aux_sym_5491 m V (I i)) (aux_sym_5491 m V (I i) ^ p)).2 (z _)) P
  have := (aux_sym_9412 a).2.2 ((F.aux_sym_7356 a).2.1 ((aux_sym_6612 T.ι (fun a h => (F.aux_sym_7356 ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine aux_sym_8022 G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((aux_lem_10966 (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (aux_sym_5491 m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [aux_sym_5491] using c.2.2.2 i) P ▸ this

end aux_sym_6671.aux_sym_9823
