import Proofs.MvPolynomial.MvpolyMatrixIdealEq8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : AuxNs4060 n l} {μ : Fin l → ℤ}

def auxDef_280 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ aux_sym_5566.G e.H Λ (⊤ : Subring A), AuxNs120 e.H.L g
theorem aux_sym_10534 (rel : aux_sym_5566.auxDef_3761) : auxDef_280 := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((aux_decl_168.coprime_iff_not_dvd.2 fun d => l.not_ge (aux_decl_168.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem aux_lem_9535 : primeDef_117 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], AuxNs4262 p A → aux_sym_6424.AuxStruct77 e.H e.μ A := fun _ _ g _ =>
  (aux_decl_173 g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ aux_decl_168 l (aux_sym_8164 e.toAuxStruct242)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem aux_sym_1952 (el : aux_sym_8539) (q : p.Prime) (h : AuxNs4262 p S) {η : R →+* S} (aux_sym_4369 : AuxNs2954 p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h aux_sym_4369 I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem aux_eq_lem_3496 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ aux_sym_5566.G H Λ (⊤ : Subring W), AuxNs120 H.L g) {σ : W →+* W} {x} (h : x ∈ AuxNs420 p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * aux_sym_2809 p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (aux_sym_1904 (u _ _ a.1).1), aux_sym_2809, aux_sym_2809, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem of_ring_hom_lem_59 (h : AuxNs4262 p A) (k : (aux_sym_6695 p A).IsMaximal) (k' : aux_sym_6695 p B ≠ ⊤) (f : A →+* B) {g : aux_sym_5046 n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (aux_lem_4324 h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ of_ring_hom_lem_150 f d)) (aux_sym_1904 u)))
theorem eq_of_ring_hom_lem_329 (w : aux_sym_4396 p W) (h : AuxNs4262 p T) (k : aux_sym_6695 p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : aux_sym_5046 n W} {a b ε : aux_sym_5046 n A} {g : aux_sym_5046 n T}
    (i : x * x' = (p : W) ^ N • 1) (aux_sym_692 : IsUnit a) (ub : IsUnit b) (h_step_2014 : IsUnit ε) (aux_sym_10248 : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := of_ring_hom_lem_176 w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := aux_sym_692.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((h_step_2014.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (aux_sym_1904 vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => aux_lem_2370 s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (injective_of_ring_hom_lem_12 s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((of_ring_hom_lem_59 w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul aux_sym_10248).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 aux_sym_692), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (aux_sym_1904 aux_sym_692)]
  · rw [Matrix.map_mul, Matrix.map_mul, aux_lem_25977 (aux_sym_1904 aux_sym_692), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (aux_sym_1904 vb), mul_nonsing_inv_cancel_right _ _ (aux_sym_1904 va)]
theorem eq_of_ring_hom_lem_199 {V : aux_sym_8950 p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : aux_sym_5046 n V.S) (x : aux_sym_5046 n W) (ε : aux_sym_5046 n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem of_ring_hom_lem_50 {f : A →+* B} (s : aux_sym_305 p f) : aux_sym_305 p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : aux_sym_4504.aux_sym_4890 m A) d, MvPowerSeries.coeff d ((p : aux_sym_4504.aux_sym_4890 m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem aux_lem_15071 (s : aux_sym_4504.aux_sym_4890 1 A) : (X 0 : aux_sym_4504.aux_sym_4890 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem ring_hom_lem_21 {j : e.W →+* O} {φ} (h : AuxNs790 e j φ) : aux_sym_8272 p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, ring_hom_lem_20⟩
def auxDef_6783 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_8836 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ aux_sym_8795 D p 3, ∀ κ₂ ∈ aux_sym_8795 D p 3,
  ∀ x₁ x₂ Γ (g : aux_sym_5046 e.s.N O), AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → IsUnit g → AuxNs5395 e N a a₁ κ₁ j x x₁ Γ →
    AuxNs5395 e N a a₂ κ₂ j x x₂ (g * Γ) → AuxNs5395 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem aux_sym_3790 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_10091 : aux_sym_8415) (aux_sym_10534 : auxDef_280) (aux_sym_6886 : ringHomCoprimeDef_3) (pr : ringHomDef_4) (aux_sym_2646 : ringHomDef_43) (st : auxDef_10349) (aux_sym_8248 : AuxNs915) : auxDef_6783 :=
  aux_lem_24481 aux_sym_10534 <| aux_lem_24481 aux_sym_6886 <| aux_lem_24481 pr <| aux_lem_24481 aux_sym_2646 <| aux_lem_24481 st <| aux_lem_24481 aux_sym_8248 <| aux_decl_580 fun D 𝒞 p _ e _ h3 _ aux_sym_8248 _ st _ aux_sym_2646 _ pr _ aux_sym_6886 _ aux_sym_10534 M aux_sym_3979 a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h aux_sym_10248 P₁ P₂ => by
  have k := aux_sym_8840 w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := aux_sym_2646 M aux_sym_3979 a m O j φ x G (4 * N + 1) (ring_hom_lem_21 o)
    (pr M aux_sym_3979 a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((aux_sym_6886 _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((aux_sym_6886 _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ :=
    st N M aux_sym_3979 a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, aux_sym_2424, ⟨-, -, h₂, a2, F₂⟩, c1, c2, aux_sym_10146⟩ :=
    st N M aux_sym_3979 a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((aux_sym_6886 _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_sym_10405 k aux_sym_10091 aux_sym_4847 h₁ h₂
  obtain ⟨v, s1, rfl⟩ := aux_sym_8663 T₂ (i₂.comp w₁) w₂ aux_sym_2424.1.2 (by rw [c1, ← aux_sym_8407]; rfl)
  obtain ⟨n', q⟩ := aux_eq_lem_3496 (aux_sym_8164 e.toAuxStruct242) (aux_sym_10534 _ fun _ => of_coprime_lem_15 k.2.1.2) l₁
  replace F₁ := F₁.pull w aux_sym_5086 aux_sym_4847 r1
  replace F₂ := F₂.pull w aux_sym_5086 aux_sym_4847 r2
  have d1 := eq_of_ring_hom_lem_199 ρ₁ π₁ g₁ n₁ I.e
  have d2 := eq_of_ring_hom_lem_199 ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, aux_sym_1252] at d2
  obtain ⟨c, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := eq_of_ring_hom_lem_329 k aux_sym_2424.1 aux_sym_2424.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (aux_sym_10248.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (aux_sym_10146.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) aux_sym_5404).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (aux_sym_4544.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, aux_sym_1252] at F₂
  have := ((aux_sym_6886 _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (aux_sym_8248 M aux_sym_3979 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c aux_sym_10046 F₁ F₂)).1 T₂ v
  rw [aux_sym_6327, ← r2.aux_sym_4775, ← h₂.aux_sym_4775, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, aux_sym_6691, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((aux_sym_6886 _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((ring_hom_lem_21 o).aux_decl_279 ((u.comp u₁).comp aux_sym_2424)) aux_sym_2424.1.1 this

def powerSeriesRingHomDef_3 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_8836 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ aux_sym_8795 D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → AuxNs3051 e a φ' x G → AuxNs3051 e a' φ' x' G' → IsUnit (aux_decl_814 e.H e.μ G) →
    AuxNs4985 φ' G G' Γ → AuxNs6441 e.H e.μ Γ → AuxNs5395 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → AuxNs5395 e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem aux_sym_4727 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_4847 : mvpolyDetRingHomDef) (sr : powerSeriesIdealRingHomDef) (aux_sym_1652 : ringHomDef_120) (aux_sym_6944 : auxDef_12274) (aux_sym_3549 : ringHomDef_31) (aux_sym_10534 : auxDef_280) (aux_sym_6886 : ringHomCoprimeDef_3) (pr : ringHomDef_4) (aux_sym_2646 : ringHomDef_43) (st : auxDef_10349)
    (aux_sym_4243 : ringHomDef_107) : powerSeriesRingHomDef_3 := aux_lem_24481 (toE (toP aux_sym_1652)) <| aux_lem_24481 (toE (toP aux_sym_6944)) <| aux_lem_24481 aux_sym_3549 <| aux_lem_24481 aux_sym_10534 <| aux_lem_24481 aux_sym_6886 <| aux_lem_24481 pr <| aux_lem_24481 aux_sym_2646 <| aux_lem_24481 st <| aux_lem_24481 aux_sym_4243 <|
  aux_decl_580 fun D 𝒞 p _ e _ h3 _ aux_sym_4243 _ st _ aux_sym_2646 _ pr _ aux_sym_6886 _ aux_sym_10534 _ aux_sym_3549 _ aux_sym_6944 _ aux_sym_1652 M aux_sym_3979 a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨h_step_30210, la, f1⟩
    ⟨h_step_51544, lb, f2⟩ h cm aux_sym_4494 P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, aux_decl_168.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, h_step_36782, i₀, z, l, nb, u₀, e1, e2⟩ := aux_sym_2646 M aux_sym_3979 a m O j φ _ _ (4 * N + 1) (ring_hom_lem_21 o)
    (pr M aux_sym_3979 a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨h_step_30210, la, aux_lem_18129 f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (eq_of_ring_hom_lem_158 _).symm)
  have Q := ((aux_sym_6886 _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := st N M aux_sym_3979 a m J φ₀ I l nb a' m' κ k T₀ h_step_36782 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, aux_sym_9569, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ aux_decl_168 u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* aux_sym_4504.aux_sym_4890 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have aux_sym_9222 : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have aux_sym_8421 : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ aux_decl_168 o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ aux_decl_168.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (aux_sym_9569.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (aux_sym_9569.2.2.1 0))⟩)
  have pm : (p : aux_sym_4504.aux_sym_4890 1 T) ∈ Ideal.span (insert (p : aux_sym_4504.aux_sym_4890 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : aux_sym_4504.aux_sym_4890 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun aux_sym_8407 _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (aux_sym_9222 _).symm)]
    exact Ideal.mem_of_dvd _ (aux_lem_15071 _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ aux_decl_168 V.pad V.aux_sym_4369 _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have aux_sym_7098 : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have aux_sym_9858 : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have aux_sym_4813 : s.comp (π.comp I.x) = τ.comp x := aux_sym_1952 el aux_decl_168 ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_32148 a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : aux_sym_4504.aux_sym_4890 1 T) ▸ sub_mem (s1 _) (x0 r))
    (eq_of_ring_hom_lem_88 fun r => (congrArg s (F.nb.1.1 r)).trans (aux_sym_9858 r))
  have aux_sym_2697 : constantCoeff.comp s = v := aux_sym_1952 el aux_decl_168 V.pad V.aux_sym_4369 u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (aux_sym_6695 p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun aux_sym_7098 c)) fun r => by
      simpa [aux_sym_9858, aux_sym_9222] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun aux_sym_8407 _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := aux_eq_lem_3496 (aux_sym_8164 e.toAuxStruct242) (aux_sym_10534 _ fun _ => of_coprime_lem_15 (aux_sym_8840 w e.toLoc).2.1.2) ln
  obtain ⟨aux_sym_2616, aux_sym_9157, -⟩ := aux_sym_4243 M aux_sym_3979 a m a' m' N κ V _ _ _ F
  have ok := (((aux_sym_3549 _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := aux_sym_6944 _ _ _ ok T rfl (Fin 1) _ _ (e.aux_sym_78 a h_step_30210) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (aux_decl_274 I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (aux_sym_1904 a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨aux_decl_667 aux_sym_4494 τ, aux_sym_1652 _ _ _ ((aux_sym_3549 _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok aux_sym_9569 (aux_lem_18129 f1 aux_sym_8421) (aux_lem_18129 f2 aux_sym_8421) (of_ring_hom_lem_214 cm aux_sym_8421)⟩
      ⟨aux_decl_667 aux_sym_9157 s, fun d _ => aux_sym_4813 ▸ of_ring_hom_lem_78 w aux_sym_4847 F.fl pa s h_step_30210 h_step_51544 d⟩)
    ((congrArg (RingHom.comp · y) aux_sym_2697).trans (aux_sym_6691.trans (RingHom.ext fun r => (aux_sym_9222 _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) aux_sym_2697).trans (aux_sym_5404.trans (Matrix.ext fun r t => (aux_sym_9222 _).symm)))
  have := ((aux_sym_6886 _ N a m a' m' κ _ _ _ _ _).2 aux_sym_2616).1 _ s
  rw [aux_sym_7098, aux_sym_4813, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.aux_sym_4775, aux_sym_8407, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((aux_sym_6886 _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using of_ring_hom_lem_150 ϑ.symm.toRingHom (of_ring_hom_lem_50 ((ring_hom_lem_21 o).aux_decl_279 u') _ d)) pa.1 this

end aux_sym_6671.aux_sym_6390
