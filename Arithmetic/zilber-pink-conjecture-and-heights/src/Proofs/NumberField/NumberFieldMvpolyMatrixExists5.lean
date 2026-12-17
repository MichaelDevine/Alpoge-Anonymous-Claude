import Proofs.NumberField.NumberFieldMvpolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs195
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open Subring (inclusion)
open aux_sym_7961 (AuxNs199 aux_sym_10149)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M' R'} {a : AuxStruct121 v C s M} {b : AuxStruct121 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem aux_sym_4985 (aux_sym_7045 : auxDef_13510) (P : W.AuxNs635 N v) (h : AuxNs346 a δ ι) : ∃ x y E, a.aux_sym_7508 x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on aux_sym_7045 P h t; ⟨x, y, E, u⟩
theorem aux_sym_400 (A : W.AuxNs5052 H N) (h : AuxNs346 a δ ι) {x} (t : a.aux_sym_7508 x y E) : ∃ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (aux_sym_3628.aux_sym_81 u δ.aux_sym_8942.le)).2.1 _ (aux_sym_7961.of_mvpoly_ring_hom_lem_17 δ.iso (aux_sym_5049 v (x.comp ι)))).2
theorem aux_decl_44 (A : W.AuxNs5052 H N) (P : W.AuxNs635 N v) (aux_sym_6332 : complexDef_643) (aux_sym_1018 : ringHomDef_87) (aux_sym_7916 : ringHomDef_51) (h : AuxNs346 a δ ι) : ∃ c ∈ W.auxDef_38 v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.AuxStruct249 v M' R) b ι' (e : a.R →+* AuxStruct121.R b), AuxNs346 b δ' ι' → δ'.aux_sym_10453 δ (.id R) → e.comp ι = ι' → aux_sym_7859 b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (aux_sym_6332 _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := aux_sym_1018 _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, aux_sym_208 h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine aux_sym_1626 A P aux_sym_7916 h' h₃ (h_step_565 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.aux_sym_9184 y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem aux_sym_173 (aux_sym_7045 : auxDef_13510) (aux_sym_10180 : auxDef_2223) (pt : AuxNs189) (aux_sym_868 : complexDef_492) (aux_sym_6332 : complexDef_643) (aux_sym_1018 : ringHomDef_87) (aux_sym_7916 : ringHomDef_51) : AuxNs335 := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := aux_sym_6332 _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => exists_of_ring_hom_lem_6 h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.aux_sym_8744.2.2
    exact ⟨(RingEquiv.ofBijective _ ((aux_sym_7045 p _ R _ hp.out δ.aux_sym_8744).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, aux_sym_4985 aux_sym_7045 P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := aux_decl_44 A P aux_sym_6332 aux_sym_1018 aux_sym_7916 h
    exact ⟨δ.aux_sym_8942.aux_sym_10587.1.2.imp fun M' e => ⟨e, δ.aux_sym_1175.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ h_step_55628 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', aux_sym_10448, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (aux_sym_7769 f e) m₀
    obtain ⟨b, j', h'⟩ := aux_sym_1018 _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := aux_decl_44 A P aux_sym_6332 aux_sym_1018 aux_sym_7916 h'
    exact ⟨b, aux_sym_208 h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h aux_sym_10448 (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => exists_of_ring_hom_lem_6 h'
        (k' _ _ y y' u (aux_sym_4421 h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := aux_sym_400 A h t
    obtain ⟨k', m', rfl⟩ := aux_sym_400 A h' t'
    obtain ⟨g, u, e⟩ := aux_lem_26682 m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ aux_sym_3262 r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : aux_sym_5046 s.N T) (z : T →+* v.V), g.map (aux_sym_5049 v (σ'.comp z)) = (g.map (aux_sym_5049 v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (aux_sym_868 _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (aux_sym_35 A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (aux_sym_7769 f e)) hk m m₁ aux_sym_3262).2.2.2 _ _ k
      (δ.aux_sym_8942.le.trans (aux_sym_4421 h t).le) (δ'.aux_sym_8942.le.trans (aux_sym_4421 h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have aux_sym_7136 : ∀ x y, (∃ E, c.aux_sym_7508 x y E) → δ.aux_sym_6738 ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact aux_sym_4421 h (aux_lem_7875 y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := aux_sym_4985 aux_sym_7045 P h'
    obtain ⟨σ, aux_sym_7769, e⟩ := (aux_sym_10180 p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.aux_sym_8744 (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : aux_sym_4014), b.1 = algebraMap _ _ q → W.aux_sym_3628 y₀ ((aux_sym_5049 v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (aux_sym_3904 hb μ)).trans (congrArg σ ((u b).aux_lem_361 (hb ▸ A.aux_lem_23390 u.aux_sym_208 q)))
    have t := aux_sym_4421 h t
    obtain ⟨y₁, h_step_11537, u, mk, cg⟩ := (δ.aux_sym_8942.aux_sym_6944 σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (aux_sym_7136 _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).aux_lem_361 (A.aux_lem_23390 t.aux_sym_208 q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((aux_sym_5049 v (x.comp ι')).comp δ'.lam) δ'.aux_sym_8942).1 fun b q hb =>
      have := (δ'.aux_sym_8942.aux_sym_6944 σ).2 (.inr aux_sym_7769) _ b.2 _ _ _ q mk cg (hb ▸ A.aux_lem_23390 (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (aux_sym_4421 h' t₀)).trans (this.aux_lem_361 (hb ▸ A.aux_lem_23390 this.1 q))
    exact exists_of_ring_hom_lem_6 h' (((pt _ _ _ δ'.aux_sym_8942).2 _ _ t').2 (((pt _ _ _ δ.aux_sym_8942).2 _ _ (aux_sym_7136 x y' (exists_of_ring_hom_lem_6 h' t'))).1 t))

end aux_sym_6671.aux_sym_2206.AuxNs195
