import Proofs.Matrix.MatrixDetIdeal9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries IsLocalRing
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_sym_3805 aux_lem_100 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 hiding aux_lem_33302
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p N M L : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {P Q U U' : aux_sym_3628 e} {h : aux_sym_5046 e.s.N e.K} {r : aux_sym_7723 e.toLoc}
  {G k k' : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} {c c' : AuxStruct121 e.w 𝒞 e.s 3} {y : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {F F' : AuxStruct153 e}
theorem aux_eq_lem_8264 (aux_sym_6833 : E.AuxStruct65 D) (f : AuxNs6498.Frame e.s y F) (q : F * aux_decl_38 α = F * aux_decl_38 β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (aux_sym_6833 (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.eq_of_matrix_lem_759, ← L.complex_eq_lem_106]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, aux_sym_6671.aux_sym_135, aux_sym_8218, mul_sub, sub_eq_zero] using congrFun₂ q a j : aux_sym_6671.aux_sym_135 _ = 0) l)) i)
theorem aux_lem_8662 {a : AuxStruct121 e.w 𝒞 e.s L} {η g} (o : AuxNs6498.Over a c η g α) : auxDef_3608 e.H ⊤ g.1 ∧ AuxNs6441 e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.aux_sym_7508 x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.aux_sym_7508 x' y F) ∧ RingHom.comp x' η = x ∧ AuxNs6498.Over a c η g 1 :=
  e.fld_1150.aux_sym_6318 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (aux_lem_3587 (Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using q))) (aux_mem_lem_249 (aux_lem_8419 o)) ((aux_lem_7875 y).symm ▸ o)
theorem aux_sym_3555 (h3 : 3 < p) (q : M.Coprime p) {a : AuxStruct121 e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : aux_sym_22 P U) (aux_sym_1615 : P.a ∈ aux_sym_8795 D p 3)
    (h_step_24557 : U.a ∈ aux_sym_8795 D p 3) (h_step_41578 : a.aux_sym_7508 x₀ P.y F₀) (o : a.aux_sym_7508 x y F₁) (n : aux_sym_2934 x₀ x) (s : c.aux_sym_7508 z y F) (s' : c.aux_sym_7508 z U.y F') :
    ∃ γ ∈ D.aux_sym_5807 3, U.y = aux_sym_79 (aux_sym_5088 γ) y ∧ F' * aux_decl_38 (aux_sym_5088 γ) = F ∧ normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := aux_lem_23561 h3 u aux_sym_10607.aux_sym_169 aux_sym_10607.aux_sym_169 aux_sym_1615 h_step_24557 M
    (Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (aux_eq_lem_2869 _ _).symm, (complex_eq_lem_569 γ).symm ▸ w, aux_lem_30736 (aux_lem_707 (fun _ => aux_lem_12701 aux_sym_1615)
    (aux_sym_939 e q g g' (of_coprime_lem_17 e q (aux_lem_17380 e q g (aux_lem_23106 h_step_41578 o n)) (aux_lem_32588 (v ▸ v'))))) w'⟩
variable (E : aux_sym_2532 e) (aux_sym_6886 : powerSeriesIdealRingHomDef) {aux_sym_445 : idealRingHomDef_10} (aux_sym_4233 : aux_sym_4553 aux_sym_445 e.toLoc) {aux_sym_3306 : idealRingHomCoprimeDef_3} (fd : aux_sym_10803 aux_sym_3306 e)
include E aux_sym_6886 aux_sym_4233 fd
theorem aux_decl_44 {a : AuxStruct121 e.w 𝒞 e.s (3 * M)} (aux_sym_9440 : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : AuxNs6498.Over a c η g 1) (u : IsUnit h.det)
    (wn : aux_sym_1456 p e.H e.μ ⊤ G) (t : auxDef_12272 c r P h G f k) (t' : auxDef_12272 a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := aux_sym_6886 p 1 _ _ aux_decl_168 E.aux_decl_88 (aux_sym_3329 E)
  have l := z.2.1 _ r.aux_sym_9569.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (det_lem_27 (of_ring_hom_lem_48 (aux_lem_8662 o).1 f'))).symm⟩
  obtain ⟨φ', l', aux_sym_8407, aux_sym_6691, G₂, aux_sym_5404, aux_sym_9087⟩ := ((fd _ _ a aux_sym_9440 c m η g 1 1 (Nat.coprime_one_left p) aux_lem_5485 o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, aux_sym_6438⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := aux_sym_2900 E.aux_lem_226 (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, aux_sym_9219 E.aux_lem_226 dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * aux_sym_4323 e (k.map constantCoeff) * aux_sym_4323 e ((g.1.map f').map constantCoeff) = h * aux_sym_4323 e ((k₁ * g.1.map f').map constantCoeff) :=
    aux_lem_11776 ((map_mul _ _ _).trans (eq_of_complex_lem_511 s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have aux_sym_5270 := (of_ring_hom_lem_48 (of_ring_hom_lem_48 (aux_lem_8662 o).1 f') constantCoeff).1.1.mul_right_cancel (aux_lem_22595 (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := aux_sym_135 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  have one := (E.K ⊤).aux_sym_62 (aux_lem_7800 e m l₀) E.aux_decl_266 (constantCoeff.comp f)
  have := (aux_sym_4233 ⊤ _ _ _ (aux_lem_7800 e m l₀) _ _ _ r.φ₁ _ _ G _ r.aux_sym_9569.1 (aux_decl_983 E aux_sym_6886) (of_ring_hom_lem_119 a3 _ v) wn (of_ring_hom_lem_48 a1 _) (aux_decl_902 aux_sym_6438 _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨aux_sym_8407, aux_sym_6691, ⟨G₂, of_ring_hom_lem_70 e (E.K ⊤) m l' l₀ z.2.2.1 l aux_sym_5404, aux_sym_9087⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans aux_sym_5270.symm⟩ ⟨a1, a2, ⟨G₁, a3, aux_sym_6438⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem aux_sym_217 {aux_sym_10689 : coprimeDef_8} (rc : aux_sym_10803 aux_sym_10689 e) {aux_sym_8492 : idealRingHomCoprimeDef_2} (aux_sym_4077 : aux_sym_10803 aux_sym_8492 e) {aux_sym_5146 : ringHomCoprimeDef_3} (aux_sym_8905 : aux_sym_10803 aux_sym_5146 e) (ψ : aux_decl_714 e) (𝔟 : aux_sym_7833 r N)
    (q : M.Coprime p) (st : 𝔟.AuxStruct23 P Q) (aux_sym_1615 : P.a ∈ aux_sym_8795 D p 3) (h_step_35739 : Q.a ∈ aux_sym_8795 D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : auxDef_12272 c r P 𝔟.h 𝔟.G f k) (t' : auxDef_12272 c' r Q (e.aux_sym_6220 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (aux_sym_6979 : r.AuxNs6116 ⊤ j (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : aux_sym_4890 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : aux_sym_6279 p (Ideal.span {u}) π) {x Y}
    (aux_sym_5355 : AuxNs462 (Ideal.span {π}) (i.comp f') x) (ty : idealRingHomDef_20 c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : AuxNs6441 e.H e.μ (Y * (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.aux_sym_9184 d s ev)
    (n : AuxNs462 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (aux_sym_5652 : aux_sym_22 P U) (h_step_5855 : aux_sym_22 Q U')
    (h_step_24557 : U.a ∈ aux_sym_8795 D p 3) (h_step_28019 : U'.a ∈ aux_sym_8795 D p 3) (o : c.aux_sym_7508 (ev.comp (i.comp f)) U.y F) (o' : c'.aux_sym_7508 (ev.comp x) U'.y F') :
    ∃ α, aux_sym_10430 D D (p ^ (2 * N)) α ∧ U'.y = aux_sym_79 α U.y ∧ normDef_41 (3 * M ^ 2) (aux_sym_4055 p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * aux_decl_38 α) = aux_sym_3836 e ((Y * (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.aux_lem_226
  have aux_sym_1492 := q.pow_left 2
  have un : ∀ {P : aux_sym_3628 e} {h b}, aux_sym_2504 P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ aux_sym_9835 w.1)
  obtain ⟨a, aux_sym_9440, _, η, g, ⟨_, s1⟩, s2, aux_sym_7136⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', h_step_20901⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, aux_sym_3262⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) aux_sym_1615 h_step_35739 a aux_sym_9440 a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := aux_decl_44 E aux_sym_6886 aux_sym_4233 fd aux_sym_9440 m aux_sym_7136 (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := aux_decl_44 E aux_sym_6886 aux_sym_4233 fd ma' m' h_step_20901 (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', aux_sym_5314, aux_sym_9805⟩ := aux_sym_4077 r ψ _ aux_sym_1492 a aux_sym_9440 a' ma' N _ _ _ _ _ _ j d aux_sym_3262 pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) aux_sym_6979 le i u π hi hu hπ
  have aux_sym_4870 := fun {A : Type} [CommRing A] (x : a.R →+* A) => of_ring_hom_lem_48 (aux_lem_8662 aux_sym_7136).1 x
  have h_step_40670 := fun {A : Type} [CommRing A] (x : a'.R →+* A) => of_ring_hom_lem_48 (aux_lem_8662 h_step_20901).1 x
  have f1 := (((aux_sym_8905 _ N a aux_sym_9440 a' ma' _ _ _ _ _ _).2 aux_sym_5314).2.1 r.aux_sym_3807.1).2
  have aux_sym_5923 := aux_sym_5810 pd.1 (of_ring_hom_lem_14 pr.up i)
  generalize aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 aux_sym_9805
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← aux_lem_25977 (det_lem_27 (aux_lem_8662 h_step_20901).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, aux_decl_340 (aux_sym_4870 _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := aux_lem_361 (E.K ⊤) (aux_lem_7800 e m' l) pd aux_sym_5355 (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) aux_lem_5485 h_step_20901 _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ aux_sym_3805 (aux_sym_3805 (aux_decl_667 (aux_lem_8662 h_step_20901).2 _) fun a b l => Subtype.ext (f1 a b l)) (aux_lem_100 (aux_decl_667 (aux_lem_8662 aux_sym_7136).2 _) (det_lem_27 (aux_sym_4870 _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((det_lem_27 (of_ring_hom_lem_48 (aux_lem_28887 a2) i)).isRegular.mul aux_sym_5923).mul (det_lem_27 (of_ring_hom_lem_48 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := aux_sym_9805 s ev v
  obtain ⟨γ, g1, aux_sym_2778, aux_sym_3055, c1⟩ := aux_sym_3555 h3 aux_sym_1492 aux_sym_5652 aux_sym_1615 h_step_24557 s1 o₁ (iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 v.1 fun w => n (f₁ w))) (aux_sym_2900 h3 (Dvd.intro _ rfl) aux_sym_7136 o₁) o
  obtain ⟨γ', g2, y2, aux_sym_2416, c2⟩ := aux_sym_3555 h3 aux_sym_1492 h_step_5855 h_step_35739 h_step_28019 s1' o₂ (iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 v.1 (aux_decl_537 (fun w => n (f₂ w)) (of_ring_hom_lem_107 ev md' n'))))
    (aux_sym_2900 h3 (Dvd.intro _ rfl) h_step_20901 o₂) o'
  have aux_sym_8244 := aux_lem_11085 g1
  refine ⟨aux_sym_5088 γ' * (α * (aux_sym_5088 γ)⁻¹), by simpa using aux_lem_5129 (aux_lem_11085 g2) (aux_lem_5129 hk (aux_lem_33225 aux_sym_8244)),
    by rw [y2, aux_sym_2778, ← aux_lem_12298, ← aux_lem_12298, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_14076 aux_sym_8244, Matrix.mul_one], ?_, ?_⟩
  · have aux_sym_10146 := aux_lem_25963 (fun _ => aux_lem_24390 γ⁻¹) (aux_lem_4726 c1)
    have aux_sym_10046 := aux_lem_707 (fun _ => aux_lem_12701 aux_sym_1615) cg
    rw [aux_eq_lem_10897] at aux_sym_10146
    rw [mul_assoc, aux_eq_lem_16587 h3 aux_sym_1615.1, mul_one] at aux_sym_10046
    rw [aux_eq_lem_7517, aux_eq_lem_7517, aux_lem_692, mul_assoc, mul_assoc]
    exact aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_24390 γ') (aux_lem_30736 (aux_lem_25963 (fun b => (aux_sym_2605.1 cg b).aux_lem_16179 (aux_sym_10707 b _)
      (aux_lem_12701 (aux_lem_15787 h_step_35739 (aux_lem_17792 h3 aux_sym_1615)))) aux_sym_10146) aux_sym_10046)) c2
  rw [e1, ← Matrix.mul_one F, ← aux_eq_lem_4216 aux_sym_8244, ← Matrix.mul_assoc F, aux_sym_3055, aux_eq_lem_12289, aux_eq_lem_12289, ← Matrix.mul_assoc F', aux_sym_2416, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (aux_sym_3836 e _), ← Matrix.mul_assoc (aux_sym_3836 e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = aux_sym_3836 e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_lem_27 (aux_sym_4870 _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end aux_sym_6671.aux_sym_4504.Y
