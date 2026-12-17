module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2
public import Proofs.MvPolynomial.MvpolyMatrixDet12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {k : Type} [Field k] (ρ : F.AuxNs353 k)

structure AuxNs6725 (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (aux_decl_45 K h) T]
  algebraMap_eq : ∀ r, algebraMap (aux_decl_45 K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : AuxNs4935 F (aux_decl_45 K h)
  aux_sym_3970 : auxDef_12311 F (aux_decl_45 K h) T
  aux_sym_9223 : auxDef_5278 aux_sym_3970
  good : auxDef_7052 F (aux_decl_45 K h) T
  standard : patch.AuxNs1447 aux_sym_3970
  fld_2496 : patch.algHomSumProdDef_2 aux_sym_9223
  aux_sym_10019 : aux_sym_9223.AuxNs506 F.rank

variable {ρ}

abbrev AuxNs6725.aux_decl_200 {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : AuxNs6725 ρ h T) : AuxNs400 (F.aux_sym_4228 ρ) T :=
  letI := P.algebra
  { fld_850 := aux_decl_45 K h
    Lift := aux_sym_2624 (aux_decl_45 K h) F.coord
    Total := T ⊗[aux_decl_45 K h] aux_sym_2624 (aux_decl_45 K h) F.coord
    algHomDef_128 := inferInstanceAs (Algebra R (aux_decl_45 K h))
    aux_sym_3970 := P.aux_sym_3970
    coord := IsScalarTower.toAlgHom k ρ.Red T
    alg_hom_fld_30 := fun r => (congrArg (fun f : aux_decl_45 K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.fld_1221
    fld_2353 := P.patch.fld_2353
    aux_sym_9004 := P.patch.aux_sym_9004
    aux_sym_9223 := P.aux_sym_9223
    aux_sym_10019 := P.aux_sym_10019 }

def localizationAlgHomDef_3 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (k : Type) [Field k] (ρ : F.AuxNs353 k) (i : F.Open) (E : Fin g → F.fld_1262) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (AuxNs6725 ρ h T)

theorem aux_lem_10228 (h₁ : localizationAlgHomDef_4) (h₂ : auxDef_11149) (h₃ : algHomDef_129)
    (h₄ : ringHomAlgHomDef_60) (h₅ : auxDef_13878) (h₆ : auxDef_7090) (h₇ : auxDef_5317) :
    localizationAlgHomDef_3 := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : aux_decl_45 K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : auxDef_7052 F (aux_decl_45 K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.aux_sym_9665
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.aux_sym_6678
    (fun c => have := π.smooth c; inferInstance) hr (π.aux_sym_597 T)
  obtain ⟨𝒟, h_step_24746⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg h_step_24746
  exact ⟨⟨hφ, π, 𝒟, μ, hg, h_step_24746, hμ, h₇ R K g F _ T π 𝒟 μ hg h_step_24746 hμ⟩⟩

theorem eq_of_alg_hom_lem_82 (h₁ : localizationAlgHomDef_4) (h₂ : ringHomAlgHomDef_14)
    (h₃ : algHomDef_142) (h₄ : detAlgHomDef) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : AuxNs6725 ρ h T)
    (P' : AuxNs6725 ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.aux_decl_200.alg_hom_aux P'.aux_decl_200, ∀ w, φ.aux_sym_9295 w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (aux_decl_45 K h) T) =
      (algebraMap (aux_decl_45 K h') T').comp (β : aux_decl_45 K h →+* aux_decl_45 K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.aux_sym_3970 P'.aux_sym_3970 β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.aux_sym_9295 w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.aux_sym_3970 P'.aux_sym_3970 P.aux_sym_9223 P'.aux_sym_9223 φ P.good
      P.standard P'.standard P.fld_2496 P'.fld_2496 e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.aux_sym_3970 P'.aux_sym_3970 φ hg e₃ hφ⟩, e₄⟩

theorem nonempty_of_localization_lem [CharZero K] (h₁ : localizationAlgHomDef_4) (h₂ : submoduleRingHomAlgHomDef_2)
    (h₃ : localizationRingHomAlgHomDef_3) (h₄ : detAlgHomDef_2) (hg : 0 < g) {h : R}
    (P : AuxNs6725 ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct)
    (hΓ : letI := P.algebra; algHomDef_148 (𝒟 := P.aux_sym_3970) Γ) (t : kˣ) :
    Nonempty (P.aux_decl_200.AuxNs6431 Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (aux_decl_45 K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (aux_decl_45 K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.aux_sym_9511 d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.aux_sym_3970 h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.aux_sym_3970 P.aux_sym_9223 u φ hg P.good P.standard
    P.fld_2496 (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v aux_sym_6589 => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.aux_sym_3970.red v) = algebraMap k (FractionRing ρ.Red) _ • P.aux_sym_3970.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 aux_sym_6589), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.aux_sym_4228 ρ).fld_139) = 1 := by
      simp [AuxNs4083.aux_sym_4228]
    rw [this]
    exact c₁

variable (ρ) in
abbrev AuxNs1859 : Type := {p : F.Open × (Fin g → F.fld_1262) // ρ.red (F.minor p.2) ≠ 0}

def AuxNs1859.auxDef_9878 (a : AuxNs1859 ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem AuxNs1859.aux_ne_zero_lem_206 (a : AuxNs1859 ρ) : ρ.red a.auxDef_9878 ≠ 0 := by
  rw [AuxNs1859.auxDef_9878, map_mul]
  exact mul_ne_zero (ρ.fld_2237 _) a.2

theorem aux_ne_zero_lem_465 (h : idealDef_21) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem ring_hom_alg_hom_eq_of_localization_lem {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem AuxNs6725.split (h₁ : auxDef_5216) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : AuxNs6725 ρ h T) : P.aux_decl_200.aux_sym_9223.AuxStruct11 :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.aux_sym_3970 P.aux_sym_9223 P.good P.standard P.fld_2496

theorem AuxNs6725.aux_decl_46 (h₁ : linIndepRingHomAlgHomDef) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : AuxNs6725 ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.aux_decl_200.aux_sym_3970.aux_sym_7565 P.aux_decl_200.aux_sym_3970.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.aux_sym_4228 ρ).rank → (F.aux_sym_4228 ρ).Func, LinearIndependent A fun b =>
        P.aux_decl_200.aux_sym_9223.aux_sym_77 y (P.aux_decl_200.aux_sym_3970.linearMapDef_2 (P.aux_decl_200.aux_sym_9223.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.aux_sym_3970 P.aux_sym_9223 P.good P.standard P.fld_2496 A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.fld_1251)

theorem AuxNs6725.aux_lem_25785 [CharZero K] [Fintype (AuxNs1859 ρ)] (h₁ : localizationAlgHomDef_4)
    (h₂ : submoduleRingHomAlgHomDef_2) (h₃ : localizationRingHomAlgHomDef_3) (h₄ : detAlgHomDef_2) (h₅ : localizationAlgHomDef)
    (h₆ : auxDef_1866) (hg : 0 < g)
    (G : AuxNs6725 ρ (∏ a : AuxNs1859 ρ, a.auxDef_9878) (FractionRing ρ.Red))
    (h0 : ∏ a : AuxNs1859 ρ, a.auxDef_9878 ≠ 0) : ∃ Γ : G.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct,
      (∀ f i, algebraMap R (aux_decl_45 K _) (F.frame f i) ∈ Γ.fld_600 1) ∧
        ∀ t, Nonempty (G.aux_decl_200.AuxNs6431 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : AuxNs1859 ρ, a.auxDef_9878)) =
      2 ^ e * algebraMap R K (∏ a : AuxNs1859 ρ, a.auxDef_9878) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.alg_hom_fld_3 a.1.1
      refine ⟨d + (F.fld_1433 + g * F.fld_2171), ?_⟩
      rw [AuxNs1859.auxDef_9878, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.aux_sym_3970 _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.alg_hom_fld_29 f i),
    nonempty_of_localization_lem h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem aux_lem_26253 (h₁ : localizationAlgHomDef_4) (h₂ : localizationAlgHomDef_3) (h₃ : ringHomAlgHomDef_14)
    (h₄ : algHomDef_142) (h₅ : detAlgHomDef) (h₆ : submoduleRingHomAlgHomDef_2)
    (h₇ : localizationRingHomAlgHomDef_3) (h₈ : detAlgHomDef_2) (h₉ : idealDef_21) (h₁₀ : algHomDef_184)
    (h₁₁ : auxDef_5216) (h₁₂ : linIndepRingHomAlgHomDef) (h₁₃ : localizationAlgHomDef) (h_step_2575 : auxDef_1866) :
    ringHomDef_5 := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, h_step_35869⟩ := aux_ne_zero_lem_465 h₉ ρ.red i₀ (ρ.fld_2237 i₀)
  let H : R := ∏ a : AuxNs1859 ρ, a.auxDef_9878
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.aux_ne_zero_lem_206
  have h_step_8519 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : AuxNs1859 ρ, a.auxDef_9878 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_step_35869⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : AuxNs1859 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.auxDef_9878) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.auxDef_9878), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : AuxNs1859 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.auxDef_9878) (hunit _ a.aux_ne_zero_lem_206),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.aux_ne_zero_lem_206)).eq_iff]
  have hP := fun a : AuxNs1859 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.auxDef_9878 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.auxDef_9878))
  have P := fun a => (hP a).some
  choose res hres using fun a => eq_of_alg_hom_lem_82 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_step_8519
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.aux_lem_25785 h₁ h₆ h₇ h₈ h₁₃ h_step_2575 hg h_step_8519
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := AuxNs1859 ρ
    Loc := Loc
    gen := G.aux_decl_200
    loc := fun a => (P a).aux_decl_200
    res := res
    aux_sym_10295 := IsFractionRing.injective ρ.Red _
    aux_sym_7249 := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    fld_2763 := fun f => hunit _ (ρ.fld_1211 f)
    split := fun a => (P a).split h₁₁
    aux_sym_3532 := Γ
    alg_hom_fld_2 := hΓ
    aux_sym_930 := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, aux_sym_6589⟩ := IsLocalization.Away.surj (ρ.red (AuxNs1859.auxDef_9878 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) aux_sym_6589
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : AuxNs1859 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.auxDef_9878)) := hx
    obtain ⟨y, hy⟩ := ring_hom_alg_hom_eq_of_localization_lem (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.auxDef_9878) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := aux_ne_zero_lem_465 h₉ (x.comp ρ.red) i hx
    let a : AuxNs1859 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.auxDef_9878)) := IsUnit.mk0 _ (by
      rw [AuxNs1859.auxDef_9878, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := ring_hom_alg_hom_eq_of_localization_lem (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).aux_decl_46 h₁₂ y⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
