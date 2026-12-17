module
public import Proofs.Derivation.DerivationMvpolyLinIndepEq
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq25
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero6
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal25
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs554
open MvPolynomial AuxNs3590

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem aeval_sum_eq_of_derivation_lem_2 (hgen : S.ω.intermediateFieldMvpolyAevalDef o ζ) (Φ : S.ω.AuxNs1344 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_step_30632 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀}
    (aux_sym_5944 : S.aux_sym_2671 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.auxDef_5983 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.aux_sym_42 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose aux_sym_1602 h_step_53698 using fun a m => mvpoly_aeval_eq_lem_117 (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨aux_sym_1780, hxP⟩ : ∃ P : S.G.AuxStruct13 L, P.AuxNs346 x :=
    AuxStruct13.aux_sym_4080 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, h_step_19109⟩ : ∃ o₁ e, S.ω.auxDef_5983 o₁ e ∧ (0 : S.G.AuxStruct13 S.E).AuxNs346 e :=
    AuxStruct13.aux_exists_lem_557 S.homogeneous _
  have h_step_1054 : Z.AuxNs3351 S.E (0 : S.G.AuxStruct13 S.E) := by
    have : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 Z := by rw [aux_sym_5944]; trivial
    exact this
  have h_step_3807 : Z.1.rep o₁ ≠ 0 := h_step_1054.aux_sym_356 (AuxStruct13.aux_lem_21389 Z) h_step_19109 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_step_21501⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_step_10824 : Z.AuxNs346 w := h_step_21501 ▸ (AuxStruct13.aux_lem_21389 Z).smul (inv_ne_zero h_step_3807)
  have hwo : w o₁ = 1 := by simp [h_step_21501, h_step_3807]
  have hwc : S.ω.auxDef_5983 o₁ w := ⟨he.1, hwo, fun i => h_step_10824.aeval_lem_2 S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_10824 h_step_19109 hwo he.2.1).1 h_step_1054
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨aux_sym_3334, h_step_45633, h_step_49585⟩ := AuxNs4208.derivation_eq_of_alg_hom_lem_2 i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) aux_sym_1780).AuxNs346 fun m => i₁ (x m) :=
    S.G.aux_lem_17408 S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).AuxNs346 fun m => i₀ (w m) :=
    S.G.aux_lem_17408 S.homogeneous _ h_step_10824
  generalize h_step_47152 : S.G.map S.homogeneous (i₁.restrictScalars S.k) aux_sym_1780 = aux_sym_2118 at hX
  generalize h_step_33335 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = aux_sym_852 at hW
  have h_step_21911 : S.aux_sym_2671 (aux_sym_2118 - aux_sym_852) = Set.univ := by
    obtain ⟨ex, hex⟩ := AuxNs4688.aux_exists_lem_169 S aux_sym_1780
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.AuxNs3351 S.E (ex - p) := by
      have : ex - p ∈ S.aux_sym_2671 Z := by rw [aux_sym_5944]; trivial
      exact this
    have := AuxNs3590.AuxNs4382.of_alg_hom_lem_202 S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_step_47152, h_step_33335, sub_sub_cancel] at this
    exact this
  let h_step_55051 := AlgebraicClosure K
  let h_step_28677 : S.E →ₐ[S.k] h_step_55051 := IsAlgClosed.lift
  letI : Algebra S.E h_step_55051 := h_step_28677.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_step_55051 := IsScalarTower.of_algebraMap_eq fun c => (h_step_28677.commutes c).symm
  have h_step_46076 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_step_55051 (ζ m)) q = algebraMap K h_step_55051 (aeval ζ q) := fun q =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.k K h_step_55051) ζ q
  have h_step_44885 : S.ω.auxDef_5983 o fun m => algebraMap K h_step_55051 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_step_55051 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_step_46076, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_step_36164⟩ : ∃ P : S.G.AuxStruct13 h_step_55051, P.AuxNs346 fun m => algebraMap K h_step_55051 (ζ m) :=
    AuxStruct13.aux_sym_4080 S.homogeneous h_step_44885.2.2 ⟨o, h_step_44885.1, by simp [hgen.1.2.1]⟩
  have h_step_10749 : (aux_sym_2118 - aux_sym_852).AuxNs3351 S.E Z₁ := AuxNs4688.aux_lem_4060 S h_step_21911 h_step_55051 Z₁
  have h_step_21084 : (aux_sym_2118 - aux_sym_852).1.rep o ≠ 0 :=
    h_step_10749.aux_sym_356 (AuxStruct13.aux_lem_21389 _) h_step_36164 (by simp [hgen.1.2.1])
  obtain ⟨y, h_step_11123⟩ : ∃ y, y = ((aux_sym_2118 - aux_sym_852).1.rep o)⁻¹ • (aux_sym_2118 - aux_sym_852).1.rep := ⟨_, rfl⟩
  have h_step_32276 : (aux_sym_2118 - aux_sym_852).AuxNs346 y := h_step_11123 ▸ (AuxStruct13.aux_lem_21389 _).smul (inv_ne_zero h_step_21084)
  have hyo : y o = 1 := by simp [h_step_11123, h_step_21084]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_32276 h_step_36164 hyo h_step_44885.2.1).1 h_step_10749 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_step_46076] at h
    exact (map_eq_zero_iff _ (algebraMap K h_step_55051).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [aux_sym_398 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (aux_sym_2118 - aux_sym_852) q' _ hq' h0
    rw [← aux_sym_398 M y hyo, h_step_11123, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := alg_hom_eq_of_intermediate_field_mvpoly_lem ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_step_30632
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_step_43800 : (aux_sym_2118 - aux_sym_852).AuxNs346 fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact h_step_32276.smul (inv_ne_zero hyb)
  have h_step_21564 : S.ω.auxDef_5983 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self h_step_30632, map_one], fun i => h_step_43800.aeval_lem_2 S.homogeneous i⟩
  have aux_sym_1515 : ∀ a, S.ω.aux_sym_42 a b (fun m => κ (ζ m / ζ b)) (aux_sym_3334.restrictScalars S.k) =
      i₁ (S.ω.aux_sym_42 a b x D) := by
    intro a
    have e1 := S.G.aux_lem_11449 S.homogeneous a (aux_sym_3334.restrictScalars S.k) h_step_43800 h_step_21564
    have e2 := S.G.aux_lem_3786 S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (aux_sym_3334.restrictScalars S.k) (fun t => h_step_49585 t) aux_sym_1780
    have aux_sym_7858 := S.G.aux_lem_3786 S.homogeneous (i₀.restrictScalars S.k) a 0 (aux_sym_3334.restrictScalars S.k)
      (fun t => by simpa using h_step_45633 t) Z
    have aux_sym_755 : S.G.aux_sym_198 S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.aux_lem_11449 S.homogeneous a _ h_step_10824 hwc]
      simp [AuxNs3590.aux_sym_42]
    rw [h_step_47152] at e2
    rw [h_step_33335, aux_sym_755, map_zero] at aux_sym_7858
    rw [← e1, map_sub, e2, aux_sym_7858, sub_zero, S.G.aux_lem_11449 S.homogeneous a _ hxP hx]
    rfl
  have h_step_43243 : (0 : S.G.AuxStruct13 L).AuxNs346 fun m => algebraMap S.E L (e m) := by
    have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_step_19109
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L aux_sym_1780 (0 : S.G.AuxStruct13 L) x _ hxP h_step_43243
  have hu : aux_sym_1780.AuxNs346 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L aux_sym_1780 (0 : S.G.AuxStruct13 L) x _ hxP h_step_43243 j l₀ hjl
    have h' : (aux_sym_1780 - 0).AuxNs346 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, h_step_54074⟩ := hxP.aux_lem_11091 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.aux_sym_42 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (aux_sym_1602 a l)
  have h_step_55675 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, aeval_eq_of_mvpoly_ring_hom_lem_11 φ hφ, h_step_55675]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ h_step_29128 h_step_51662 aux_sym_989
    have aux_sym_5952 : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        mvpoly_aeval_of_derivation_lem_3 φ hφ Δ D h_step_29128 h_step_51662 x]
      simp only [J, map_sum, map_mul]
    have hq := aeval_sum_of_derivation_lem_2 Δ (fun m => φ (Λ m)) aux_sym_989 N (fun a => d a l) (fun a => aux_sym_1602 a l)
      (fun a => h_step_53698 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, aux_sym_5952, aeval_eq_of_mvpoly_ring_hom_lem_11 φ hφ]
  let h_step_36736 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_step_48308 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_step_37776 : ∀ c : S.k, h_step_36736 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_step_36736, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_step_18507 : ∀ c : S.k, h_step_48308 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_step_48308]
  have aux_sym_9614 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_step_36736 P = 0 → h_step_48308 P = 0 := fun P hP =>
    ring_hom_alg_hom_eq_zero_of_mvpoly_lem i₁ i₀ hi w e hwe P hP
  have h_step_18886 : ∀ m, h_step_48308 (Λ m) = c * x m := by
    intro m
    rw [hΛ L h_step_48308 h_step_18507]
    have := congrFun h_step_54074 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have h_step_16731 : (Sum.elim (fun t => h_step_48308 (C (x t))) fun s => h_step_48308 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_step_48308]
    rw [h_step_16731]
  have h_step_33016 : ∀ m, h_step_36736 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_step_36736 h_step_37776]
    have h_step_16731 : (Sum.elim (fun t => h_step_36736 (C (x t))) fun s => h_step_36736 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_step_36736]
    rw [h_step_16731]
  have hcb : h_step_48308 (Λ b) = c := by rw [h_step_18886, hx.2.1, mul_one]
  have hMb : h_step_36736 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ aux_sym_9614 _ h0)
  have h_step_50658 : h_step_36736 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := aux_sym_9614 _ h0
    rw [hΛ L h_step_48308 h_step_18507] at this
    rw [← this]
    have h_step_16731 : (Sum.elim (fun t => h_step_48308 (C (x t))) fun s => h_step_48308 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_step_48308]
    rw [h_step_16731]
  have h_step_711 : (aux_sym_2118 - aux_sym_852).AuxNs346 fun m => h_step_36736 (Λ m) := by
    have h := S.G.sound M aux_sym_2118 aux_sym_852 _ _ hX hW j l₀ (by rw [← h_step_33016]; exact h_step_50658)
    have e' : (fun m => h_step_36736 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_step_33016
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := h_step_32276.aux_lem_11091 h_step_711
  have h_step_3475 : ∀ m, h_step_36736 (Λ m) / h_step_36736 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have h_step_10494 : h_step_36736 Q = 0 := by
    rw [key M h_step_36736 h_step_37776 (aux_sym_3334.restrictScalars S.k) (fun t => by simpa [h_step_36736] using h_step_49585 t)
      (fun s => by simpa [h_step_36736] using h_step_45633 (w s)) hMb]
    simp only [h_step_3475]
    have h_step_31245 : ∀ a, h_step_36736 (C (v a)) = S.ω.aux_sym_42 a b (fun m => κ (ζ m / ζ b)) (aux_sym_3334.restrictScalars S.k) :=
      fun a => by rw [aux_sym_1515 a]; simp [h_step_36736, v]
    simp only [h_step_31245]
    rw [← aeval_sum_eq_of_derivation_lem_6 S.homogeneous Φ hb h_step_30632 d hd κ (aux_sym_3334.restrictScalars S.k) l, sub_self, mul_zero]
  have h_step_52295 := aux_sym_9614 Q h_step_10494
  rw [key L h_step_48308 h_step_18507 (D.restrictScalars S.k) (fun t => by simp [h_step_48308]) (fun s => by simp [h_step_48308])
    (by rw [hcb]; exact hc)] at h_step_52295
  have hxq : ∀ m, h_step_48308 (Λ m) / h_step_48308 (Λ b) = x m := fun m => by
    rw [h_step_18886, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at h_step_52295
  rcases mul_eq_zero.1 h_step_52295 with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [h_step_48308, v] using h

end AuxNs3019.AuxNs3294.AuxNs554
