import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq38

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38 AuxNs38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n N : ℕ} {c c' : AuxNs165 μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : aux_sym_6279 A N n} {P' : aux_sym_6279 A' N n} {𝓔 h_step_38375 : Matrix (Fin N) (Fin D.n) μ.M}

theorem ring_hom_alg_hom_of_det_lem {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : aux_sym_5046 D.n ℚ} (h : D.Hom D α) (u : IsUnit (aux_decl_38 α).det) {π} (p : μ.AuxNs1905 α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (aux_decl_38 α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := matrix_eq_lem_2 re.lie.1
  have l : ∀ x, (aux_decl_38 α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((aux_decl_38 α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (aux_decl_38 α).map (algebraMap ℂ μ.M) := by
    have := eq_of_matrix_ring_hom_lem_18 h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (eq_of_derivation_complex_lem_20 _ _).symm, ?_, ?_⟩,
    eq_of_matrix_lem_921 (X := (aux_decl_38 α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [alg_hom_complex_eq_of_det_lem, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (of_matrix_lem_57 (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((aux_decl_38 α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => eq_of_derivation_complex_lem_20 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := eq_of_matrix_ring_hom_lem_18 re.lie.2 (π : μ.M →+* μ.M) ((aux_decl_38 α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem sum_eq_lem_733 (j : Fin n) (r : aux_sym_3583 D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact sum_eq_lem_272 c c' j _
theorem sum_lem_72 (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem aux_eq_lem_10189 (h_step_33489 : P'.AuxNs149) (re : Real c P (ψ.comp φ) 𝓔) (h_step_15910 : Real c' P' (ψ.comp φ') h_step_38375)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : aux_sym_5046 N F, h_step_38375 = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (aux_sym_3583 D.n μ.M) := ⟨⟨{r | ∃ e : aux_sym_3583 N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have aux_sym_10448 : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using aux_mem_lem_2680 h_step_33489 h_step_15910 U (fun a => aux_sym_10448 _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact sum_lem_72 (c := c) b ▸ U.sum_mem fun i _ => aux_sym_10448 _ ((h_step_15910.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (sum_eq_lem_733 (c := c) j _)).mpr (U.sum_mem fun i _ => aux_sym_10448 _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (eq_of_matrix_lem_667 ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem aux_decl_92 (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (aux_sym_7230 : auxDef_1437) (inj : Function.Injective ψ) (ok : P.AuxNs149) (h_step_33489 : P'.AuxNs149) (re : Real c P (ψ.comp φ) 𝓔)
    (h_step_15910 : Real c' P' (ψ.comp φ') h_step_38375) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.aux_sym_328 φ P' φ' d e ∧ h_step_38375 = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := aux_eq_lem_10189 h_step_33489 re h_step_15910 (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', aux_sym_7719⟩ := aux_eq_lem_10189 ok h_step_15910 re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := matrix_eq_lem_2 re.lie.1
  obtain ⟨Y', hY'⟩ := matrix_eq_lem_2 h_step_15910.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (h_step_15910.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := eq_of_ring_hom_lem_58 ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := eq_of_ring_hom_lem_58 ψ _
  have aux_sym_5223 : ∀ x, h_step_38375 *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, aux_eq_lem_2050]
  have aux_sym_3 : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (aux_sym_3 (aux_decl_336 hY' ?_)), fun x => aux_sym_3 (aux_decl_336 hY ?_)⟩, inj.comp_left ?_, fun i => aux_sym_3 (aux_decl_336 hY ?_),
    aux_sym_3 (aux_decl_336 hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, sum_eq_lem_272 c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((h_step_15910.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← aux_sym_7719, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, h_step_15910.lie.2, aux_sym_5223]
  · obtain ⟨a0, a1⟩ := eq_zero_of_matrix_lem_30 ok re hY
    obtain ⟨aux_sym_3389, aux_sym_8407⟩ := eq_zero_of_matrix_lem_30 h_step_33489 h_step_15910 hY'
    have := aux_eq_lem_6491 h_step_33489 h_step_15910 ((aux_sym_10594 c' aux_sym_1524 aux_sym_7230 aux_sym_3389 aux_sym_8407).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [aux_sym_3389, sum_lem_72 (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [sum_lem_72 (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [aux_sym_8407, show c'.row [i] b = _ from sum_eq_lem_733 (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← sum_eq_lem_272 c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, h_step_15910.lie.2, ← mulVec_mulVec, mulVec_sub h_step_38375, mulVec_mulVec _ h_step_38375 Y', hY', one_mulVec,
      show h_step_38375 *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from aux_sym_5223 (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [aux_eq_lem_2050, am', q]
    exact this
  · have a := of_matrix_lem_57 ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.aux_sym_281 φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [aux_sym_6279.aux_sym_281, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (h_step_15910.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact sum_eq_lem_272 c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (h_step_15910.co b).2.2.1.trans ((sum_lem_72 (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem aux_surjective_lem_18 {T : aux_sym_6157} (va : auxDef_663) {g : T.G} {π} (p : aux_sym_5800 g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955, aux_eq_lem_9955, aux_eq_lem_9955]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem aux_sym_9143 (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (va : auxDef_663) (aux_sym_7230 : auxDef_1437) : algHomSubringComplexDef :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 h_step_38375 g π π' _ ok h_step_33489 _ _ s re h_step_15910 p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := ring_hom_alg_hom_of_det_lem h_step_15910 h (det_lem_41 g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact aux_decl_92 aux_sym_1524 aux_sym_7230 ψ.injective ok h_step_33489 re this (fun i f => (s i f).1) fun i => (aux_surjective_lem_18 va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (eq_of_derivation_complex_lem_20 _ _).symm⟩

theorem aux_lem_21738 {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.aux_sym_10408 ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, aux_sym_8753, aux_sym_10939, _, h_step_45198⟩ := up
  ⟨fun b => ⟨(congrArg φ (h_step_45198 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((h_step_45198 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (aux_sym_8753 ▸ (re.co b).2.2.1 :), ((h_step_45198 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [aux_sym_6279.ad, aux_sym_10939]; rfl)⟩
theorem eq_of_ring_hom_lem_34 {φ : A →+* μ.M} (ok : P.AuxNs149) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : aux_sym_5046 D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (aux_mem_lem_2680 ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : aux_sym_3583 D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem aux_lem_29650 {s : AuxNs38} {P : aux_sym_6279 A s.N n} {ε : A →+* A'} {g} (h : aux_sym_5294 P ε g) (σ : A' →+* F) : aux_sym_5294 P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := eq_of_matrix_ring_hom_lem_18 h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, aux_sym_6279.ad, eq_of_ring_hom_lem_58, eq_of_ring_hom_lem_248] at this
    exact this⟩

theorem aux_sym_358 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (va : auxDef_663) (aux_sym_4711 : auxDef_5558) (aux_sym_7230 : auxDef_1437) (nn : auxDef_4023) (fr : auxDef_9268) : auxDef_8584 :=
    fun D s l H ν 𝒬 E₀ sh aux_sym_3597 T o m K μ ψ a c x L P 𝓔 aux_sym_3262 aux_sym_5923 aux_sym_3354 hL ok re => by
  have r := aux_sym_5923 x aux_sym_3354
  have hy := r.1
  obtain ⟨⟨h_step_17664, aux_sym_1850⟩, ⟨𝒟, aux_sym_4725⟩, -⟩ := sh.inv
  replace aux_sym_1850 := fun g => (aux_sym_1850 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_step_17664.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := matrix_eq_lem_2 aux_sym_3597.2.1.1
  obtain ⟨S, hS⟩ := aux_sym_4711 _ _ L P ∅ ok
  have pt : ∀ y, c.aux_sym_8954 y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      aux_sym_9184 μ y ((aux_sym_6682 (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.aux_sym_3590 y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, h_step_30929, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh aux_sym_3597 K μ c B P₁ _ 𝓔 y ε h_step_30929 (aux_lem_21738 up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((aux_sym_1850 k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (AuxNs3395.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).aux_decl_130 r.1 d
    obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(aux_sym_6682 (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', aux_eq_lem_12757, ((aux_sym_1850 k).1 m).2 Q a, eq_of_ring_hom_lem_52, ← aux_sym_3055, ← aux_sym_2416,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvpoly_eq_of_matrix_ring_hom_lem_2, ← mvpoly_eq_of_matrix_ring_hom_lem_2, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have aux_sym_1771 : Countable aux_sym_4014.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ aux_sym_4014) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure aux_sym_4014 ℂ := mem_algebraicClosure_iff.2 ((a2 _ aux_sym_1771).2.1 ((aux_sym_6682 (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (aux_sym_6682 (Int.castRingHom ℂ) (aux_decl_38 δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := aux_lem_29650 gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (aux_sym_3262.cm x cm _ _ ((aux_sym_3262.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := aux_sym_4725 (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.aux_sym_8325.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (aux_sym_6682 (Int.castRingHom ℂ) g Q) j)⟩
        rw [mvpoly_eq_of_matrix_ring_hom_lem_2, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, aux_eq_lem_12757 _ k, ((aux_sym_1850 k).1 m).2 Q a, eq_of_ring_hom_lem_52])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := aux_sym_9377 aux_sym_3262 hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((eventually_nhds_lem_2 r).and (eventually_nhds_mem_lem_5 hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have aux_sym_2778 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine aux_eq_lem_6491 ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((aux_sym_7230 D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((aux_sym_3597.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb aux_sym_2778 w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = aux_sym_6682 (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← eq_of_ring_hom_lem_52, h Q a, ← aux_eq_lem_12757, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, aux_sym_6713⟩, h⟩ := aux_decl_412 aux_sym_3262 hL (fun _ : Unit => (aux_sym_6682 (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (aux_sym_6682 (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => aux_eq_lem_3427 aux_sym_3262 va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_sym_3262.aux_sym_5807 γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (aux_decl_38 (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := eq_of_ring_hom_lem_34 ok re fx
        (eq_of_det_alg_hom_lem (det_lem_41 γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * aux_sym_10665.aux_sym_364 D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, aux_sym_6691, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh aux_sym_3597 β aux_sym_8407 Q q)
      rw [mvpoly_eq_of_matrix_ring_hom_lem_2, mvpoly_eq_of_matrix_ring_hom_lem_2, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [mvpoly_eq_of_matrix_ring_hom_lem_2, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← aux_sym_2778, ← Matrix.mul_assoc, aux_eq_lem_12757, n,
        ← aux_eq_lem_12757, Matrix.mul_assoc, aux_sym_2778, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (aux_sym_6682 (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (aux_decl_192 aux_sym_1033 (by
      filter_upwards [nb, eventually_nhds_mem_lem_5 hy fun i => lm (g i), eventually_nhds_mem_lem_5 hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (aux_sym_9184.aux_sym_191 m ⟨p' i, rfl⟩)
      refine ⟨aux_sym_4323 K.toAuxStruct68 m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (aux_sym_3262.cm x cm g _ ((aux_sym_3262.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((aux_sym_9184.aux_sym_39 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (aux_sym_9184.aux_sym_256 m).2))
  exact ⟨f i () * ⟨_, aux_lem_33411 aux_sym_3262 hL va _ aux_sym_6713⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => aux_sym_6713 (by rw [z]; exact (aux_sym_9184.aux_sym_256 hy).2)])⟩

end aux_sym_6671.aux_sym_7961.P
