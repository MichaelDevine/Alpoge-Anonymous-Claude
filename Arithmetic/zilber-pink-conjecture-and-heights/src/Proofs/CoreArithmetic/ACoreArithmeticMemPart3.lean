import Proofs.CoreArithmetic.AMatrixZmodIff
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
section
variable {n l m : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem core_arithmetic_mem_lem_442 {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : CoreArithmeticNs1920 n A} (h : g ∈ MatrixLinearNs1452.G H Λ ⊤) : g.map φ ∈ MatrixLinearNs1452.G H Λ ⊤ :=
  (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u _ _ => Submonoid.mem_comap.2 ((MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 φ ν u).symm ▸ MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν trivial trivial)))
    (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b x _ => Submonoid.mem_comap.2 ((MatrixLinearNs1452.matrix_eq_lem_446 φ h2 i x).symm ▸ MatrixLinearNs1452.matrix_linear_le_lem_2054 a b trivial)) :
      MatrixLinearNs1452.G H Λ ⊤ ≤ (MatrixLinearNs1452.G H Λ ⊤).comap φ.mapMatrix) h
theorem witt_subspace_eq_of_ideal_lem_12 {a : CoreArithmeticNs812 n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : SchemesCurvesNs588 H a (Ideal.span {π}) x x' Y) :
    SchemesCurvesNs588 H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q P' Q' : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ}
  {a u η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {c : ComplexAnalyticNs64 e.w C e.s 3} {h : CoreArithmeticNs1920 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def MatrixLinearNs942 : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : CoreArithmeticNs1920 e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ MatrixLinearNs806 D p ∧ c.ArtinGaloisNs2186 x y E ∧ CoreArithmeticNs740 C y y' u τ ∧
  c.ArtinGaloisNs2186 (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem core_arithmetic_eq_lem_9248 (s : CoreArithmeticNs3204 τ P P') (t : Eq P' Q') : CoreArithmeticNs3204 τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, matrix_linear_iff_lem_538 v t, w, y', k, k', E, m, l, schemes_curves_eq_lem_24 r t⟩
theorem core_arithmetic_eq_lem_9490 {x} (u : ArtinGaloisNs1958 P c x h) (g) : ArtinGaloisNs1958 (P.matrix_linear_exists_lem g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := schemes_curves_exists_lem_172 u; matrix_linear_exists_lem_586 u.1 (by rw [Matrix.mul_assoc]; exact schemes_curves_eq_lem_3746 w g) k o
theorem core_arithmetic_eq_lem_25444 (s : CoreArithmeticNs3204 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : CoreArithmeticNs3204 τ (P.matrix_linear_exists_lem g) (P'.matrix_linear_exists_lem (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, core_arithmetic_eq_lem_9490 u g, ?_, w, y', k, k', _, m, l, schemes_curves_eq_lem_3746 r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact core_arithmetic_eq_lem_9490 v _
variable (h3 : 3 < p) (fn : IsZetaLseriesExistsPred2) (G : ArtinGaloisNs636 e τ τ')
include h3 fn G
theorem core_arithmetic_eq_lem_2806 (s : CoreArithmeticNs3204 τ P P') (t : MatrixLinearNs2828 P.y P.a y a) (m : CoreArithmeticNs740 C y y' u τ) : MatrixLinearNs2828 P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (coprime_eq_lem_38 r).symm.trans (core_arithmetic_eq_lem_8916 h3 fn t (G.matrix_eq_lem_2602 h3 k l) m)
theorem core_arithmetic_eq_lem_9502 (s : MatrixLinearNs942 P P' τ τ') (s' : MatrixLinearNs942 Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, h_step_hyp_13088, u₁, E₁', h₁, w₁, -, o₁, r₁, h_step_hyp_28310, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = mvpoly_poly_eq_lem_4 α y), (rfl : a₁ = matrix_linear_prop_lem_860 p α * a), f⟩ := schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 w) (schemes_curves_eq_lem_24 t w₁)
  obtain ⟨k, -, -, j⟩ := matrix_linear_prop_of_coprime_lem_6 h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    matrix_linear_mem_lem_1272 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := core_arithmetic_exists_lem_1144 h3 fn hk r r₁
  refine schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 v) (schemes_curves_eq_lem_24 ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' h_step_hyp_28310 j, Matrix.map_mul, Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_4908 (s : CoreArithmeticNs3204 τ P P') : MatrixLinearNs942 P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨z, b, F, t', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨y', j, r⟩ := G.ex (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((core_arithmetic_eq_lem_2806 h3 fn G s (coprime_eq_lem_38 t) r).symm.trans (coprime_eq_lem_38 t')).core_arithmetic_eq_of_matrix_lem_476 h3 (matrix_mem_lem_130 r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, matrix_mem_lem_166 g o', schemes_curves_eq_lem_24 (schemes_curves_prop_lem_1308 g rfl rfl (Matrix.mul_assoc _ _ _)) (schemes_curves_eq_lem_1018 t')⟩
theorem matrix_linear_exists_lem_996 {x} (u : ArtinGaloisNs1958 P c x h) : ∃ P', CoreArithmeticNs3204 τ P P' ∧ ArtinGaloisNs1958 P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', j, r⟩ := G.ex (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (matrix_linear_lt_lem_42 u.2.1.1)
  obtain ⟨F, s⟩ := schemes_curves_exists_lem_152 (P := ⟨y', j * a, h.map τ * E'⟩) (core_arithmetic_eq_lem_8916 h3 fn (coprime_eq_lem_38 t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := matrix_linear_exists_lem_586 (h := h.map τ) u.1 matrix_eq_lem_1000 (matrix_mem_lem_130 r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem polynomial_rings_eq_lem_4798 (s : CoreArithmeticNs3204 τ P P') (s' : CoreArithmeticNs3204 τ Q Q') (t : Eq P Q) : Eq P' Q' := core_arithmetic_eq_lem_9502 h3 fn G (core_arithmetic_eq_lem_4908 h3 fn G s) (core_arithmetic_eq_lem_4908 h3 fn G s') t
theorem core_arithmetic_eq_lem_8546 {x} (s : CoreArithmeticNs3204 τ P P') (u : ArtinGaloisNs1958 P c x h) : ArtinGaloisNs1958 P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := matrix_linear_exists_lem_996 h3 fn G u; matrix_linear_iff_lem_538 v (polynomial_rings_eq_lem_4798 h3 fn G r s matrix_eq_lem_1000)
theorem core_arithmetic_eq_lem_6342 (n : WittSubspaceNs70 D p) (s : CoreArithmeticNs3204 τ P P') (g : η ∈ MatrixLinearNs806 D p) : CoreArithmeticNs3204 τ (P.core_arithmetic_eq_lem_134 η) (P'.core_arithmetic_eq_lem_134 η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := core_arithmetic_eq_lem_4908 h3 fn G s
  obtain ⟨_, _, _, t⟩ := artin_galois_exists_lem_962 h3 n m (schemes_curves_eq_lem_1472 w η) (core_arithmetic_mem_lem_1212 k g) o
  obtain ⟨_, s', -⟩ := matrix_linear_exists_lem_996 h3 fn G t
  exact core_arithmetic_eq_lem_9248 s' (core_arithmetic_eq_lem_9502 h3 fn G (core_arithmetic_eq_lem_4908 h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, schemes_curves_eq_lem_1472 w η, core_arithmetic_mem_lem_1212 k g, o, r, o',
    by rw [← mul_assoc]; exact schemes_curves_eq_lem_1472 v η⟩ matrix_eq_lem_1000)
theorem core_arithmetic_eq_lem_24348 (s : CoreArithmeticNs3204 τ P P') (s' : CoreArithmeticNs3204 τ Q Q') (t : PolynomialRingsNs6 P Q) : PolynomialRingsNs6 P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (matrix_linear_lt_lem_42 (schemes_curves_mem_lem_226 w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (matrix_linear_lt_lem_42 (schemes_curves_mem_lem_226 w' u'.2.1).1)
  refine ideal_le_lem_80 (core_arithmetic_eq_lem_2806 h3 fn G s (coprime_eq_lem_38 w) r) (core_arithmetic_eq_lem_2806 h3 fn G s' (coprime_eq_lem_38 w') r') (matrix_mem_lem_130 r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.matrix_linear_prop_of_mvpoly_poly_lem_16 h3 m c r' (matrix_linear_lt_lem_42 (matrix_linear_mem_lem_586 sp))
  have h_step_hyp_50836 := matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g)) k
  obtain ⟨γ', g', rfl, f⟩ := (core_arithmetic_eq_lem_8916 h3 fn ⟨1, _, Nat.coprime_one_left p, matrix_linear_mem_lem_924 g, (core_arithmetic_eq_lem_4192 _ _).symm, rfl⟩ r r₁).core_arithmetic_eq_of_matrix_lem_476 h3 (matrix_mem_lem_130 r.1 k)
    (matrix_mem_lem_130 r₁.1 h_step_hyp_50836)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 h_step_hyp_50836) q) (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_518 r'.1) cg)⟩
theorem core_arithmetic_eq_lem_2264 (s : CoreArithmeticNs3204 τ P P') (s' : CoreArithmeticNs3204 τ Q Q') (t : ArtinGaloisNs2082 P Q) : ArtinGaloisNs2082 P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨core_arithmetic_eq_lem_24348 h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, core_arithmetic_eq_lem_8546 h3 fn G s' v, by rwa [G.co, G.nu], witt_subspace_eq_of_ideal_lem_12 τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact core_arithmetic_eq_lem_8546 h3 fn G s u
theorem core_arithmetic_eq_lem_2196 (G' : ArtinGaloisNs636 e τ₂ τ₂') (s : CoreArithmeticNs3204 τ P P') (s' : CoreArithmeticNs3204 τ₂ P' Q') : CoreArithmeticNs3204 (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.matrix_eq_lem_2602 h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := schemes_curves_exists_lem_152 (core_arithmetic_eq_lem_2806 h3 fn G' s' (coprime_eq_lem_38 r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, core_arithmetic_eq_lem_8546 h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem core_arithmetic_prop_lem_1222 (s : CoreArithmeticNs3204 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : MatrixLinearNs2044 P h b) :
    MatrixLinearNs2044 P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.matrixDetDef_36 _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.matrixDetDef_36 _).1 a.2))
  have t' := witt_subspace_eq_of_ideal_lem_12 χ t
  rw [map_natCast, show χ.comp (e.artinGaloisDef_1360.comp x) = e.artinGaloisDef_1360.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨core_arithmetic_mem_lem_442 two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact core_arithmetic_eq_lem_8546 h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem core_arithmetic_eq_lem_4600 (grp : IsMatrixLinearExistsPred648) (fn : IsZetaLseriesExistsPred2) : IsCoreArithmeticExistsPred470 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, ArtinGaloisNs2546, ArtinGaloisNs678, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := deriv_zmod_eq_of_mvpoly_poly_lem_2 h3 fn ArtinGaloisNs678
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (matrix_linear_exists_lem_996 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨polynomial_rings_eq_lem_4798 h3 fn G s s', core_arithmetic_eq_lem_24348 h3 fn G s s', core_arithmetic_eq_lem_2264 h3 fn G s s'⟩, fun η g => core_arithmetic_eq_lem_6342 h3 fn G (schemes_curves_eq_of_coprime_lem ArtinGaloisNs2546) s (G2 g),
    core_arithmetic_eq_lem_25444 s _ (co f), fun P'' s' => by rw [pow_succ']; exact core_arithmetic_eq_lem_2196 h3 fn G G' s s', fun h b => core_arithmetic_prop_lem_1222 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem abs_eq_lem_1284 (grp : IsMatrixLinearExistsPred648) (fn : IsZetaLseriesExistsPred2) : IsLogPrimeCardExistsPred6 := fun D C g IsCoreArithmeticExistsPred526 =>
  let ⟨c, _, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (deriv_zmod_eq_of_mvpoly_poly_lem_2 (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.matrixLinearDef_800⟩

end PureShimura.CoreArithmeticNs1734.A
