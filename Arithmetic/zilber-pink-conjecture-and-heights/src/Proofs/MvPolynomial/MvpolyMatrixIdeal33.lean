import Proofs.Derivation.DerivationMatrixDetMem3
import Proofs.Matrix.MatrixSubmoduleLinearMapMem7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 (AuxStruct224 of_ring_hom_lem_90 aux_lem_27110 of_ring_hom_lem_25 ideal_of_prime_lem_6 aux_lem_7800 aux_exists_lem_184)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p M N L L' : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {y y' z z' : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ}
  {u u' v v' κ : aux_sym_5046 D.n (aux_sym_1633 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : AuxStruct121 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem aux_sym_2900 (h3 : 3 < p) (l : 3 ∣ L) {c : AuxStruct121 e.w 𝒞 e.s L'} {η g x E} (o : AuxNs6498.Over a c η g 1) (h : a.aux_sym_7508 x y E) :
    c.aux_sym_7508 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, aux_eq_lem_8533, Matrix.mul_one, ← aux_sym_9219 h3 l h h1] at q
  rwa [aux_lem_7875, q] at h2
theorem aux_sym_484 : e.w.auxDef_8896 e.v.σ := fun x m => e.toLoc.aux_sym_117.2 ((e.v.fr x).2 ((e.aux_sym_3482 x).1 m))
variable (τ' ι u) in
structure aux_sym_6157 : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', aux_sym_1861 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', AuxNs6498.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.aux_sym_7508 x y E → aux_sym_1861 𝒞 y y' v e.v.σ → normDef_41 L v u → ∃ E', b.aux_sym_7508 ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.aux_sym_7508 z y E ∧ c.aux_sym_7508 (τ'.comp z) y' E'
theorem aux_sym_677 (g : aux_sym_5046 e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem aux_eq_lem_4420 (b h : aux_sym_5046 e.s.N e.K) : (e.aux_sym_6220 b N h).map e.σ = e.aux_sym_6220 (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.aux_sym_6220, Loc.aux_sym_6220, Matrix.map_mul, ih]
theorem aux_sym_7058 {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : aux_sym_5046 e.s.N e.K} (h : g ∈ aux_sym_5566.G e.H Λ S) : g.map e.σ ∈ aux_sym_5566.G e.H Λ S :=
  aux_decl_900 two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.ringHomDef_149 ⟨a, h⟩).2]) le_rfl h
theorem aux_lem_15586 {Λ b h G} (w : e.aux_sym_7879 Λ b h G) : e.aux_sym_7879 Λ (b.map e.σ) (h.map e.σ) (G.map e.ringHomDef_149) := ⟨aux_sym_7058 (.inl rfl) w.1, of_ring_hom_lem_53 w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_61, map_natCast] at this
  exact this⟩
theorem of_ring_hom_lem_10 {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : aux_sym_4504.AuxNs297 e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem aux_lem_10359 (aux_sym_6886 : powerSeriesIdealRingHomDef) (bij : Function.Bijective e.ringHomDef_149) {r : aux_sym_7723 e.toLoc} {Λ b h h' G G' Γ} (o : auxDef_1028 e.toLoc r Λ N b h h' G G' Γ) :
    auxDef_1028 e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.ringHomDef_149)) (G'.map (MvPowerSeries.map e.ringHomDef_149))
      (Γ.map (MvPowerSeries.map e.ringHomDef_149)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩, n, n'⟩ := o
  have c := aux_sym_13 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  generalize hs : MvPowerSeries.map e.ringHomDef_149 = s at c ⊢
  have aux_sym_10237 : ∀ g : aux_sym_5046 e.s.N e.W, (g.map e.ringHomDef_149).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.ringHomDef_149 (g i j)).symm
  have hh : ∀ {G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)}, (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ (G.map s) → (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show aux_decl_814 e.H e.μ (G.map s) = s (aux_decl_814 e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.ringHomDef_149 f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), auxDef_3608 e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨of_ring_hom_lem_48 (a2 k m).1 s, by rw [← aux_sym_341 e.ringHomDef_149, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.ringHomDef_149, aux_lem_15586 w, aux_lem_15586 w', ?_, ⟨⟨of_ring_hom_lem_53 pr.wn.1 _, of_ring_hom_lem_53 pr.wn.2 _⟩, of_ring_hom_lem_14 pr.up _, aux_decl_902 pr.aux_sym_1126 _ rfl⟩,
    ⟨g₀.map e.ringHomDef_149, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, eq_of_ring_hom_lem_222], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_61, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [aux_sym_10237, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [aux_sym_10237, ← eq_of_ring_hom_lem_222 s, ← Matrix.map_mul, ← Matrix.map_mul, aux_sym_6438, Matrix.map_mul (L := _ * _)]
  · rw [aux_sym_6135, aux_sym_10237, aux_decl_370 s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 (a2 β (by simp)).1 _))]
  · rw [aux_sym_10237, ← Matrix.map_mul, aux_sym_1912, Matrix.map_mul]
  · rw [aux_sym_10237, a7, Matrix.map_mul]
section
variable (K : AuxStruct224 p e.H e.μ ⊤) (T : aux_sym_6157 u τ' ι)
include T
theorem aux_sym_6157.aux_decl_311 (φ φ' i) : derivationRingHomSumDef e.H (e.aux_sym_78 a φ) (e.aux_sym_78 b φ') (a.d i) (.id _) ι.toRingHom (1 : aux_sym_5046 _ _)⁻¹ := by
  rw [derivationRingHomSumDef, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : aux_sym_5046 _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem aux_sym_6157.aux_decl_309 (P : AuxNs4262 p A) {x x' Y} (h : idealRingHomDef_20 a (Ideal.span {(p : A)}) x x' Y) :
    idealRingHomDef_20 b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := aux_exists_lem_184 e T.m.1
  obtain ⟨φ', l'⟩ := aux_exists_lem_184 e T.m.2
  have := pull K (aux_lem_7800 e T.m.1 l) K (aux_lem_7800 e T.m.2 l') aux_lem_28096 (T.aux_decl_311 φ φ') (ideal_of_prime_lem_6 K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [aux_sym_341, aux_sym_341, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact aux_lem_27110 this _ _
theorem aux_sym_6157.aux_sym_425 (P : AuxNs4262 p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : ringHomDef_135 a φ G x k) : ringHomDef_135 b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : AuxNs6498.Lift b φ' := fun f => by
    have := of_ring_hom_lem_25 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := aux_lem_7800 e T.m.1 l₀
  have := aux_lem_9779 K o K (aux_lem_7800 e T.m.2 l') aux_lem_28096 (T.aux_decl_311 φ₀ φ') aux_sym_10933.aux_lem_30365 ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.aux_sym_62 (aux_lem_7800 e T.m.2 l') (ideal_of_prime_lem_6 K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [aux_sym_341, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [aux_sym_341, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : AuxStruct77 e e.v.σ τ')
include G
theorem aux_sym_2997 : τ'.comp e.ι = e.ι.comp e.ringHomDef_149 := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem aux_eq_lem_2673 (aux_sym_6886 : powerSeriesIdealRingHomDef) (K : AuxStruct224 p e.H e.μ ⊤) (T : aux_sym_6157 u τ' ι) {r : aux_sym_7723 e.toLoc} {P : aux_sym_3628 e} {h F f k} (m : aux_sym_1861 𝒞 P.y y' u e.v.σ)
    (aux_sym_1615 : P.a ∈ aux_sym_8795 D p 3) (t : auxDef_12272 a r P h F f k) : ∃ Q : aux_sym_3628 e, Q.a = u * P.a ∧ aux_sym_8668 e.v.σ P Q ∧ auxDef_12272 b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.ringHomDef_149)) (((MvPowerSeries.map e.ringHomDef_149).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.ringHomDef_149)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, aux_sym_9701, z, aux_sym_9003, aux_sym_6212⟩ := T.on _ _ _ _ _ o m aux_sym_6933
  obtain ⟨aux_sym_5271, w, m, l⟩ := m
  have z := aux_sym_6886 p 1 _ _ aux_decl_168 r.aux_sym_9569.1.1 r.aux_sym_9569.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, aux_sym_4421 (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) aux_sym_9701
    (by rw [← q]; exact aux_lem_10780) aux_sym_1615 aux_sym_9003, aux_sym_4421 aux_sym_9701 aux_lem_10780 (aux_lem_15787 aux_sym_5271 aux_sym_1615) aux_sym_6212, fun f => G.co _,
    y', w, u, _, m, l, aux_lem_10780⟩, T.aux_sym_425 K z.2.2.1 (z.2.1 _ r.aux_sym_9569.1) ⟨φ₀, l₀, of_ring_hom_lem_106 t _ (aux_sym_13 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, aux_sym_2997 G] at o'
  · rw [aux_sym_677, Matrix.map_mul]; rfl
include h3
theorem ring_hom_exists_of_coprime_lem (c : M.Coprime p) {a : AuxStruct121 e.w 𝒞 e.s (3 * M)} (aux_sym_9440 : a ∈ e.𝒜 _) (m : aux_sym_1861 𝒞 y y' u e.v.σ) :
    ∃ (b : AuxStruct121 e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), aux_sym_6157 u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, aux_sym_9404, ι, ⟨c₀, aux_sym_9701, j, s, s'⟩, t⟩ := e.fld_1150.aux_sym_7062 _ τ' _ _ _ w (.inl aux_sym_484) G.co h a aux_sym_9440
  have c' := (aux_sym_10146 h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨aux_sym_9440, aux_sym_9404⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.fld_1150.iso _ a aux_sym_9440 b aux_sym_9404 c₀ aux_sym_9701 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (aux_lem_5527 m' c' (aux_lem_30736 (l' _ m' c') (aux_lem_30736 q (aux_lem_4726 (l _ m' c')))))
  have aux_sym_9003 := aux_sym_2900 h3 (Dvd.intro M rfl) s'.2 o
  have aux_sym_6212 := aux_sym_2900 h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, aux_sym_341, aux_sym_341, Matrix.one_mul] at aux_sym_9003 aux_sym_6212
  exact ⟨E', o', c₀, aux_sym_9701, _, aux_sym_9003, aux_sym_6212⟩
variable (fn : auxDef_5492) (aux_sym_5630 : auxDef_10135) (c : M.Coprime p) {a a' b b' : AuxStruct121 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : aux_sym_6157 u τ' ι) (T' : aux_sym_6157 u' τ' ι') (h_step_36973 : κ ∈ aux_sym_8795 D p 3)
include fn aux_sym_5630
theorem aux_lem_22132 (o : aux_decl_482 e N α y) (m : aux_sym_1861 𝒞 y z v e.v.σ) (m' : aux_sym_1861 𝒞 (aux_sym_79 α y) z' v' e.v.σ) (q : aux_sym_4055 p β * v = v' * aux_sym_4055 p α) :
    aux_decl_482 e N β z := by
  obtain ⟨d, β₀, h_step_29885, θ, h, c, k, k', rfl, t, h_step_13968, s, s', q'⟩ := o
  obtain ⟨w, aux_sym_4542⟩ := (e.aux_sym_9828.fix _ (.inl aux_sym_484)).2
  obtain ⟨W, aux_sym_6175, l⟩ := G.aux_sym_5702 _ _ _ aux_sym_4542
  have aux_sym_5687 : aux_sym_1861 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨aux_sym_6175, w, aux_sym_4542, l⟩
  have f := (aux_lem_4247 t).mul ((aux_lem_4247 e.aux_sym_9828.aux_sym_7902).pow N)
  rw [← aux_lem_12298, q', aux_lem_12298, aux_lem_19745 e.aux_sym_7269.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := aux_eq_lem_13768 h3 fn k aux_sym_5687 m
  obtain ⟨β₁', k₁', -, q₁'⟩ := aux_eq_lem_13768 h3 fn k' aux_sym_5687 m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, h_step_13968, s, s', aux_lem_30062 (aux_eq_lem_10746 h3 aux_sym_6175.1 ?_)⟩
  rw [aux_eq_lem_7517, aux_eq_lem_7517 β₁', mul_assoc, mul_assoc, q₁, ← eq_of_prime_lem_71 h3 aux_sym_5630 e.toAuxStruct292 aux_sym_5687 f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← aux_eq_lem_7517, ← aux_eq_lem_7517, q']
include c T T' h_step_36973
theorem aux_exists_lem_8 {ξ aux_sym_444 Γ} (o : aux_decl_482 e N α y) (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) : ∃ β z, aux_decl_482 e N β z ∧
    AuxNs2322 e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp aux_sym_444).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.aux_sym_378 h3 m0 c m₀ (aux_mem_lem_249 (aux_lem_8419 s))
  obtain ⟨z', v', m', g2⟩ := G.aux_sym_378 h3 m0 c m₀' (aux_mem_lem_249 (aux_lem_8419 s'))
  obtain ⟨β, h_step_21579, rfl, w⟩ := aux_eq_lem_13768 h3 fn k m m'
  obtain ⟨E₁, aux_sym_9003, c₁, aux_sym_9701, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, aux_sym_6212, c₂, mc', ζ', aux_sym_1252, aux_sym_8663⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (aux_decl_168 (p := p)).ne_zero)
  refine ⟨β, z, aux_lem_22132 h3 G fn aux_sym_5630 o m m' w, h_step_21579, ?_, E₁, E₂, aux_sym_9003, aux_sym_6212, ?_⟩
  · have i := aux_iff_lem_890.1 m.1.2.2
    have := aux_lem_707 (aux_iff_lem_890.1 m₀.1.2.2) (aux_lem_25963 i (aux_lem_4726 g1))
    rw [mul_assoc, aux_eq_lem_4967 h3 m₀.1.1, aux_eq_lem_16587 h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (aux_sym_4055 p β), ← aux_eq_lem_4967 h3 m.1.1, ← mul_assoc, w]
    exact aux_lem_30736 (aux_lem_707 i (aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_12701 m'.1) g) (aux_lem_707 (fun _ => aux_lem_12701 h_step_36973) g2)))
      (aux_lem_25963 (fun _ => aux_lem_12701 (aux_lem_15787 m₀'.1 h_step_36973)) this)
  rw [G.sg c₁ aux_sym_9701 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 aux_sym_1252 m m' w r2 aux_sym_8663
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem of_ring_hom_lem_39 (bij : Function.Bijective e.ringHomDef_149) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.ringHomDef_149) {x x' Γ}
    (h : AuxNs5395 e N a a' κ j x x' Γ) :
    AuxNs5395 e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.ringHomDef_149.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← of_ring_hom_lem_10 (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ aux_sym_444 Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := aux_exists_lem_8 h3 G fn aux_sym_5630 c T T' h_step_36973 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← of_ring_hom_lem_10 (σ := σ) (by rw [aux_sym_2997 G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.aux_sym_3482 _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.aux_sym_3482 _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn aux_sym_5630 c T T' h_step_36973
theorem aux_sym_616 (fn : auxDef_5492) (aux_sym_5630 : auxDef_10135) (aux_sym_7314 : auxDef_6781) (aux_sym_6886 : powerSeriesIdealRingHomDef) (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (grp : auxDef_14198) (aux_sym_2177 : ringHomDef_156) :
    auxDef_13654 := fun D 𝒞 g aux_sym_10991 => by
  obtain ⟨c1, -, K⟩ := aux_sym_10933.aux_decl_203 ty nat aux_sym_7426 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_2177⟩ := aux_sym_2177 D 𝒞 g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, ⟨k', aux_sym_9236, aux_sym_4183, aux_sym_7150⟩, st⟩ aux_sym_6792 aux_sym_5078 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace aux_sym_2177 := fun P => (aux_sym_2177 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)
  have h3 := K.hp.2
  simp only [pow_one] at aux_sym_2177
  obtain ⟨τ', G⟩ := (aux_lem_33386 h3 fn grp).1
  have bij := (aux_sym_7314.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, aux_lem_10359 aux_sym_6886 bij 𝔞.ok⟩, rfl, rfl, ⟨_, aux_sym_7058 (.inr rfl) aux_sym_5336, aux_decl_667 aux_sym_5555 e.σ.toRingHom,
    ?_⟩, ⟨_, aux_sym_7058 (.inr rfl) aux_sym_9236, aux_decl_667 aux_sym_4183 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (aux_sym_2177 P P' aux_sym_6792).2.2.2.2 _ _ aux_sym_3657
    rwa [Matrix.map_mul] at this
  · have := (aux_sym_2177 Q Q' aux_sym_5078).2.2.2.2 _ _ aux_sym_7150
    rwa [Matrix.map_mul, aux_eq_lem_4420] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, aux_sym_9440, ma', aux_sym_1615, h_step_35739, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => aux_mem_lem_249 (aux_lem_8419 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => aux_mem_lem_249 (aux_lem_8419 o.1))
  obtain ⟨b, ι, T⟩ := ring_hom_exists_of_coprime_lem h3 G (c.pow_left 2) aux_sym_9440 m
  obtain ⟨b', ι', T'⟩ := ring_hom_exists_of_coprime_lem h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, aux_sym_7167, t1⟩ := aux_eq_lem_2673 G aux_sym_6886 K T m aux_sym_1615 t
  obtain ⟨Q₂, a2, aux_sym_4350, t2⟩ := aux_eq_lem_2673 G aux_sym_6886 K T' m' h_step_35739 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := aux_sym_13 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  rw [aux_eq_lem_4420, ← aux_decl_370 _ (ring_hom_eq_lem_72 q N)] at t2
  have ψ' := of_ring_hom_lem_39 h3 G fn aux_sym_5630 (c.pow_left 2) T T' (aux_lem_15787 h_step_35739 (aux_lem_17792 h3 aux_sym_1615)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.aux_decl_309 K r.aux_sym_3807.1 fun φ => of_ring_hom_lem_90 s (ty φ) (of_ring_hom_lem_25 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, aux_decl_370 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.ringHomDef_149), Matrix.map_mul (f := MvPowerSeries.map e.ringHomDef_149),
    aux_lem_25977 (det_lem_27 z), aux_eq_lem_14773 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((aux_sym_2177 P P' aux_sym_6792).1 _ _ aux_sym_7167).1 e1, ((aux_sym_2177 Q Q' aux_sym_5078).1 _ _ aux_sym_4350).1 e2, T.m.2, T'.m.2, a1 ▸ aux_lem_15787 m.1 aux_sym_1615,
    a2 ▸ aux_lem_15787 m'.1 h_step_35739, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end aux_sym_6671.aux_sym_4504.Y
