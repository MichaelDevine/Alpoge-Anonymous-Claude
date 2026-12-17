import Proofs.Matrix.MatrixIdealRingHom18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.T
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_10933 K A MvPowerSeries Filter Topology
open aux_sym_7836 (AuxNs781)

theorem aux_sym_2745 {R : Type} [CommRing R] (φ : R →+* PowerSeries ℂ) {a : R} (h : IsIntegral ℤ a) : φ a = .C (φ a).constantCoeff := by
  obtain ⟨r, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ a) (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible
    (h.map_of_comp_eq (Int.castRingHom ℂ) φ (RingHom.ext_int _ _))))
  rw [← e]; exact congrArg _ (PowerSeries.constantCoeff_C r).symm
theorem aux_lem_4806 {s : AuxStruct242} {m : ℕ} {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] {t : Fin m → R} {B t' B'}
    {ψ : R →+* PowerSeries A} {Z} (G : AuxStruct77 s.H s.μ A) (τ : A →+* A') (ι : R' →+* R)
    (e : ∀ i, ι (t' i) = t i ∧ ∀ c, ι (B' i c) = B i c) (h : aux_sym_9970 s t B ψ Z) :
    aux_sym_9970 s t' B' ((PowerSeries.map τ).comp (ψ.comp ι)) (τ ∘ Z) := by
  obtain ⟨Y, a, b, c⟩ := h
  have d : ∀ f : PowerSeries A, (f.map τ).derivativeFun = f.derivativeFun.map τ := fun f => PowerSeries.ext fun i =>
    (PowerSeries.coeff_derivative _ i).trans ((congrArg τ (PowerSeries.coeff_derivative f i)).trans (by simp)).symm
  have b := aux_decl_667 b (PowerSeries.map τ)
  have c := congrArg (Matrix.map · (PowerSeries.map τ)) c
  rw [Matrix.map_mul, (G.map PowerSeries.C).aux_eq_lem_8174] at b
  simp only [Matrix.map_mul, ← aux_eq_lem_10227] at c
  refine ⟨Y.map (PowerSeries.map τ), (congrArg τ.mapMatrix a).trans (map_one _), ?_, (Matrix.ext fun _ _ => d _).trans (c.trans ?_)⟩
  · convert b using 3; funext i; simp
  · congr 2; funext i; simp [d, e]

section
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {Λ : aux_sym_5566.AuxStruct24 e.l} {P U : aux_sym_3628 e} {Δ : AuxNs444 Λ P} {ρ : ℝ}
  {ev aux_sym_6025 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : aux_sym_5046 e.s.N ℂ}
theorem ideal_lem_36 (h3 : 3 < p) (o : Δ.aux_sym_7508 ρ U ev g) {t : e.w.V} (t0 : t ≠ 0) (aux_sym_3055 : ∀ x, aux_sym_6025 (.C x) = e.ι x) (aux_sym_2416 : ∀ i, t ∣ aux_sym_6025 (X i) - ev (X i)) :
    AuxNs462 (Ideal.span {t}) ev aux_sym_6025 := fun G => by
  obtain ⟨π, c, -, d⟩ := aux_sym_4537 (e := e.toLoc) p fun i => ev (X i)
  obtain ⟨k, hk⟩ := aux_decl_198 (s := π) (c.elim (fun u => by rw [u]; exact (aux_lem_27631 h3).aux_sym_117) fun ⟨i, u⟩ => by
    rw [u]; exact (o.2.2.1 i).trans_lt o.2.2.2.1) t0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (aux_sym_5200.aux_eq_lem_244 (f := q.comp ev) (g := q.comp aux_sym_6025) (I := (Ideal.span {π}).map q)
    (aux_lem_32548 (J := ⊥) (k := k) inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (hk.trans Ideal.mk_ker.ge)))
    (fun i => Ideal.mem_map_of_mem q (Ideal.mem_span_singleton.2 (d i))) (fun x => congrArg q ((o.2.1 x).trans (aux_sym_3055 x).symm)) fun i =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (aux_sym_2416 i))).symm) G).symm
theorem aux_sym_5356.on (E : aux_sym_5356 e) (N : aux_sym_696 e.toLoc Δ.a (aux_sym_78 Δ.c) Δ.F Δ.k⁻¹) (r1 : (p : ℝ)⁻¹ ≤ ρ) (o : Δ.aux_sym_7508 ρ U ev g) {Y Z}
    (y : aux_sym_6522 e.H Δ.a (Ideal.span {(p : e.w.V)}) ev aux_sym_6025 Y) (t : ad e.H.L _ Z ^ 3 = 0) (fl : AuxNs6441 e.H e.μ (ex e.H (-Z) * 1 * Y⁻¹)) :
    (∃ Q, AuxNs11 U g (aux_sym_4028 e Z) Q) ∧ ∀ Q, AuxNs11 U g (aux_sym_4028 e Z) Q → Δ.aux_sym_7508 ρ Q aux_sym_6025 (g * aux_sym_3836 e Y⁻¹) := by
  obtain ⟨r, v1, v2, v3, aux_sym_5719, aux_sym_3314⟩ := o
  have w := E.aux_sym_7314.2 p e.toLoc
  have aux_sym_1197 : auxDef_3608 e.H ⊤ Δ.k := ⟨Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Y', y', -⟩ := ((E.K ⊤).ty _ _ _ (aux_decl_7 aux_sym_3314.1) _ _ _ (ev.comp Δ.F) (aux_sym_6025.comp Δ.F) E.aux_sym_2167 fun f => y.1 _).1
  have q := N _ _ _ _ _ Y Y' E.aux_sym_2167 y.1 y y'
  rw [aux_lem_25977 (det_lem_27 aux_sym_1197), aux_lem_25977 (det_lem_27 aux_sym_1197)] at q
  replace q := congrArg (·⁻¹) q
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 _))] at q
  have ay := aux_sym_10933.T.aux_decl_416 E.v (E.K Λ) Δ.ok.1 ⟨p, aux_lem_27631 E.aux_lem_226, y⟩
  obtain ⟨_, aux_sym_3824, aux_sym_1959⟩ := E.G
  have gi := mul_mem aux_sym_5719 ((E.aux_decl_416 e.ι (E.aux_decl_416 e.ι (aux_sym_3824.aux_sym_3679 (map_natCast e.ι _ ▸ aux_sym_1959.map e.ι) ay.1 ay.2)).2.1).2.2 e.w.V.subtype)
  have pf := aux_sym_3853 (x := e.ι) (x' := aux_sym_6025.comp MvPowerSeries.C) w.2.2.2.1 w.2.2.2.2.1.2 E.v fun x => by rw [← v1]; exact y.1 _
  rw [mul_one] at fl
  refine (E.mk' t (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) aux_sym_5719).1.1.1 (of_ring_hom_lem_48 aux_sym_1197 ev) (aux_decl_667 Δ.iso.2.1 _) aux_sym_3314 y' (by
    rw [mul_assoc, q, ← mul_assoc]; exact aux_sym_3805 fl (aux_decl_667 Δ.iso.2.1 _))).imp_right fun m Q s =>
    ⟨aux_lem_15017 E.aux_lem_226 r s.1.1, DFunLike.congr_fun pf, fun j => ?_, v3, gi, ?_⟩
  · rw [← sub_add_cancel (aux_sym_6025 _) (ev (X j))]
    exact (e.v.aux_sym_2268 _ _).trans (max_le ((aux_iff_lem_35.1 (Ideal.mem_span_singleton.1 (y.1 _))).trans (aux_lem_102.trans_le r1)) (v2 j))
  · have := m Q s
    rwa [q, map_mul, ← mul_assoc] at this

theorem of_power_series_alg_hom_lem (aux_sym_5103 : auxDef_3111) (aux_sym_10479 : mvpolyPolyComplexDef_4) (s : Top.auxDef_13952 D) {M : ℕ} (L : aux_sym_7836.AuxNs34 p M) (aux_sym_2167 : AuxNs4262 p e.w.V) {w : ℂ → aux_sym_3583 D.n ℝ} {i}
    (aux_sym_5420 : ∀ f ∈ D.aux_sym_4913, AnalyticAt ℂ (fun ζ => f (w ζ)) 0) (aux_sym_8270 : ∀ᶠ ζ in 𝓝 0, w ζ ∈ D.X) (z0 : C.θ 3 (w 0) i ≠ 0)
    {ρ : _ → PowerSeries e.w.V} (aux_sym_8814 : ∀ j, aux_decl_553 (fun ζ => aux_sym_9078.F.aux_sym_138 (C.θ 3) i (w ζ) j) ((ρ j).map e.w.V.subtype))
    {y : (PowerSeries e.w.V →ₐ[e.w.V] e.w.V) → _} (aux_sym_1371 : ∀ ev, AuxNs6498.AuxStruct76 e.w C i (y ev) ∧ ∀ j, (ev (ρ j) : ℂ) = C.θ 3 (y ev) j / C.θ 3 (y ev) i)
    (val : ∀ n f, AuxNs781 C e.v M n f → ∃ S : PowerSeries e.w.V, f (w 0) / C.θ 3 (w 0) i ^ n = S.constantCoeff ∧
      ∀ ev, f (y ev) / C.θ 3 (y ev) i ^ n = ev S) {n φ} (aux_sym_4243 : AuxNs781 C e.v M n φ) {S} (hS : ∀ ev, φ (y ev) / C.θ 3 (y ev) i ^ n = ev S) :
    aux_decl_553 (fun ζ => φ (w ζ) / C.θ 3 (w ζ) i ^ n) (S.map e.w.V.subtype) := by
  have bs := (C.base 3 three_pos dvd_rfl).1
  have nz := aux_sym_8270.and ((aux_sym_5420 _ (bs.aux_sym_5811 i)).continuousAt.eventually_ne z0)
  obtain ⟨κ, wt⟩ := bs.full
  have aux_sym_1319 := (aux_sym_5103 D C p e.v κ M wt L.1 L.2.1).1
  obtain ⟨m, G, aux_sym_3888, hG⟩ := aux_sym_10479 D C κ M n φ i s wt L.1 L.2.1 ((aux_sym_1319 n φ).1 aux_sym_4243) _ aux_sym_8270.self_of_nhds z0
  have : ∀ b, ∃ T, aux_decl_553 (fun ζ => G b (w ζ) / C.θ 3 (w ζ) i ^ (n + m)) T ∧
      (T, fun ev => G b (y ev) / C.θ 3 (y ev) i ^ (n + m)) ∈ aux_sym_2288 e.w.V := fun b => by
    obtain ⟨aux_sym_4243, R, r1, r2⟩ := hG b
    obtain ⟨β, aux_sym_3389, h_step_34112⟩ := (aux_sym_1319 _ _).2 aux_sym_4243
    obtain ⟨T, h0, hT⟩ := val _ _ h_step_34112
    have q : ∀ {y} {v : ℂ}, (β • G b) y / C.θ 3 y i ^ (n + m) = v → β⁻¹ * v = G b y / C.θ 3 y i ^ (n + m) := fun v => by
      rw [← v, Pi.smul_apply, smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ aux_sym_3389]
    have mm := (aux_sym_2288 _).smul_mem (aux_mem_lem_2119 T) β⁻¹
    rw [Prod.smul_mk, show β⁻¹ • (fun ev => _) = _ from funext fun ev => q (hT ev)] at mm
    have aux_sym_1372 := fun j => aux_mem_lem_2119 (ρ j)
    simp only [(aux_sym_1371 _).2] at aux_sym_1372
    exact ⟨_, of_mvpoly_poly_lem_78 aux_sym_8814 ((aux_sym_5420 _ aux_sym_4243.1).div ((aux_sym_5420 _ (bs.aux_sym_5811 _)).pow _) (pow_ne_zero _ z0)) (nz.mono fun ζ v => r1 _ v.1 v.2) r2
      (eq_zero_of_complex_lem_27 aux_sym_2167 (rel _ (r := fun ev => aux_sym_9078.F.aux_sym_138 (C.θ 3) i (y ev)) aux_sym_1372 mm R) fun ev => r1 _ (aux_sym_1371 ev).1.1 (aux_sym_1371 ev).1.2.1) (q h0), mm⟩
  choose T t1 t2 using this
  have q : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → G true y / C.θ 3 y i ^ (n + m) - G false y / C.θ 3 y i ^ (n + m) = φ y / C.θ 3 y i ^ n :=
    fun y v z => by rw [← sub_div, ← aux_sym_3888 y v, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ z)]
  have z := sub_mem (sub_mem (t2 true) (t2 false)) (aux_mem_lem_2119 S)
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at z
  rw [← sub_eq_zero.1 (eq_zero_of_complex_lem_27 aux_sym_2167 z fun ev => sub_eq_zero.2 ((q _ (aux_sym_1371 ev).1.1 (aux_sym_1371 ev).1.2.1).trans (hS ev)))]
  exact of_nhds_lem_3 (aux_sym_6951.sub_mem (x := (T true, _)) (y := (T false, _)) (t1 true) (t1 false)) (nz.mono fun ζ v => q _ v.1 v.2)
end
variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_12687)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red
theorem aux_sym_8017 (lx : complexAnalyticNhdsDef_3) (aux_sym_1652 : ringHomDef_120) : ringHomDef_103 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_4982 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_1652 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : aux_sym_5356 e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := aux_sym_7314.2 p e.toLoc
  obtain ⟨o, aux_sym_2072, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨i, P₀, aux_sym_10648, u⟩ := Δ.aux_sym_3947
  have aux_sym_1197 : auxDef_3608 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : aux_sym_696 e.toLoc Δ.a (aux_sym_78 Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (aux_decl_7 u.1) fun i =>
    h2 Λ p _ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242) _ _ _ o _ _ _ _ ⊤ _ e.ringHomDef_149 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (aux_lem_7800 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (aux_sym_2072 i).2, pc⟩ ⟨1, K.aux_sym_62 o (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 o.pad.1) _, (one_mul _).symm⟩ aux_sym_2616
      (aux_lem_28022 aux_sym_9157 (det_lem_27 aux_sym_1197)) _ (aux_sym_7769 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun aux_sym_4565 => ?_, fun ρ U ev g v => ⟨⟨(E.aux_decl_416 (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (of_ring_hom_lem_48 aux_sym_1197 ev).1, aux_decl_667 f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s aux_sym_6886 m => ?_, fun B aux_sym_6025 aux_sym_9577 aux_sym_3055 aux_sym_2416 => ?_⟩⟩⟩
  · have := aux_lem_8412 (E.eq aux_sym_10648 aux_sym_4565 ⟨aux_sym_4565.1, _, _, _, (of_ring_hom_lem_48 aux_sym_1197 (e.ι.comp constantCoeff)).1, aux_decl_667 f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, aux_sym_4429 aux_sym_10648.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.aux_decl_416 e.W.subtype i).2.2 e.K.subtype, aux_sym_4737 u this⟩
  · obtain ⟨Z, rfl, t⟩ := aux_lem_12302 s
    rw [pow_one] at aux_sym_6886 m
    have t := aux_sym_8712 t p
    obtain ⟨aux_sym_6025, Y, -, y, -, f'⟩ := aux_sym_5 K o E.aux_sym_2167 ev (aux_lem_31527 (aux_lem_11257 E.aux_sym_1573 (aux_eq_zero_lem_239 t) (aux_sym_8288.aux_sym_191 fun i z => m i fun q => z (Subtype.ext q))) aux_lem_28096)
      (aux_lem_14316 aux_lem_30365)
    exact ⟨aux_sym_6025, _, (E.on N r1 v y t f').2 Q aux_sym_6886⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_9577
  have pd := ideal_of_prime_lem_8 aux_decl_168 E.aux_lem_226 E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev aux_sym_6025 pd (ideal_lem_36 E.aux_lem_226 v (pow_ne_zero _ aux_decl_421) aux_sym_3055 fun i => aux_iff_lem_35.2 ((aux_sym_2416 i).trans (aux_eq_lem_7604 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.aux_sym_7426 _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [aux_lem_30365 i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.aux_sym_1573.aux_sym_9805 z z z)
  have q := aux_sym_2931 E.aux_sym_1573 (aux_sym_8712 t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (aux_sym_8712 t _) (of_det_lem_14 (by rw [mul_one, q]; exact aux_lem_30365) fl (det_lem_27 (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), aux_lem_5333 t, s, m Q s⟩

theorem aux_lem_81 (lx : complexAnalyticNhdsDef_3) : auxDef_4466 := fun D C g s => (aux_sym_4982 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s).imp fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : auxDef_3608 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := aux_lem_25959 (σ := Fin e.s.m) E.v
  have G := K.aux_sym_1573 _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.fld_1150.fn _ c u.1
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : aux_sym_3583 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : AuxNs1402 e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [aux_sym_5944, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.aux_sym_9805 z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := aux_sym_5 K (aux_decl_7 u.1) (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 pa) (MvPowerSeries.C.comp x)
    (aux_lem_31527 (aux_lem_11257 G (aux_eq_zero_lem_239 (aux_sym_8712 t p)) fun _ _ => trivial) (of_ring_hom_lem_48 a MvPowerSeries.C)) (aux_lem_14316 (aux_decl_667 f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      aux_sym_6522 e.H (aux_sym_78 c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      AuxNs6441 e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := aux_decl_667 fl τ
    rw [Matrix.map_mul, Matrix.map_mul, aux_lem_25977 (det_lem_27 ay), G.aux_eq_lem_8174, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨of_ring_hom_lem_90 τ y (of_ring_hom_lem_25 τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F aux_sym_6886 r => ?_⟩
  · obtain ⟨aux_sym_3129, aux_sym_1305⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [aux_sym_5944, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, AuxStruct77.aux_eq_lem_5043,
      one_mul, show j.map (RingHom.id _) = j from rfl] at aux_sym_1305
    have a0 := of_ring_hom_lem_48 ay constantCoeff
    have := aux_sym_3805 (aux_lem_100 aux_sym_1305 (det_lem_27 (aux_lem_31527 a (aux_lem_28887 a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (det_lem_27 a0), nonsing_inv_mul_cancel_right _ _ (det_lem_27 a)] at this
    have x0 := K.aux_sym_2534 (aux_decl_7 u.1) E.aux_sym_2167 aux_sym_3129.1 aux_sym_3129 this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v aux_sym_6589 using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : aux_sym_1288 constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.fld_1150.eta _ c u.1 i' f₀ co
    have d0 := aux_sym_4978 (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← aux_sym_6589] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨aux_sym_2778, f1⟩ := key L.aux_decl_359 (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 (aux_lem_1545 E.v)
    rw [show L.aux_decl_359.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at aux_sym_2778
    rw [(K.ty _ _ _ (aux_decl_7 u.1) _ _ _ _ _ pd aux_sym_2778.1).1.unique aux_sym_2778 (K.aux_sym_62 (aux_decl_7 u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.aux_sym_7426 _ _ _ (aux_decl_7 u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 aux_lem_28096 fun i j l => by
      rw [aux_lem_30365 i j l]; exact dvd_zero _).unique (y₁ := -(L.aux_decl_359 ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact of_det_lem_7 (aux_decl_667 f _) (det_lem_27 (of_ring_hom_lem_48 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, AuxStruct77.aux_eq_lem_5043, one_mul]; exact aux_lem_30365⟩
    refine funext fun k => (smul_eq_zero.1 ((aux_sym_6589 k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, aux_sym_5944, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨aux_sym_2778, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := aux_eq_lem_1743 E.aux_lem_226 dvd_rfl r ((E.mk' (aux_sym_8712 (by rw [eq_of_ring_hom_lem_54, t, Matrix.map_zero _ (map_zero _)]) _) i a f u aux_sym_2778 f1).2 Q (by
        convert aux_sym_6886 using 1; funext i; simp [aux_sym_5944, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩

theorem aux_sym_215 : auxDef_9912 := fun _ _ _ lx aux_sym_5103 aux_sym_10479 aux_sym_1132 aux_sym_7620 aux_sym_6297 _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_4982 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_6297 g.toAuxStruct242
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r aux_sym_10448 ln
  have E : aux_sym_5356 e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 aux_sym_6297 l c0
  have h3 := E.aux_lem_226
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, h_step_41578, rfl⟩ := aux_eq_lem_1743 h3 L.2.1 r u₀
  obtain ⟨g, aux_sym_9945, ξ, F₀, aux_sym_9350, hξ⟩ := e.aux_sym_7617.2.2.2.aux_sym_5928 p aux_decl_168 e.fix.1 e.w y (aux_lem_8419 h_step_41578)
  obtain ⟨c, aux_sym_9701, ι, x, hx, ht, -, on⟩ := e.fld_1150.aux_sym_7911 g aux_sym_9945 (ξ.codRestrict e.w.V hξ) y F₀ aux_sym_9350
  have o : c.aux_sym_7508 x y F₀ := (on _ _ _).2 (hx ▸ aux_sym_9350)
  have lo := lx D _ _ _ (aux_lem_10368 o)
  obtain ⟨q, -, rfl⟩ := complex_eq_lem_128 lx (aux_lem_10368 o) (aux_lem_10368 h_step_41578)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => aux_sym_4421 aux_sym_9701 v.2 (aux_lem_15787 (aux_mem_lem_2759 L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.aux_sym_158 u u₀
  rw [v, mul_assoc, show j₀.map _ * aux_sym_3836 e j = _ from (map_mul (aux_sym_3836 e) _ _).symm] at r ln u
  replace a := aux_lem_31527 (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := aux_sym_3805 f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := aux_lem_12302 aux_sym_10448
  have t' := aux_lem_13096 (aux_lem_28887 a) t
  replace ln : aux_sym_5109 e.toAuxStruct242 F₀ (aux_sym_4028 e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(aux_lem_5333 t').1, ln.2.mono fun ζ m => aux_iff_lem_1267.1 (by
    have := of_complex_lem_858 lx (aux_iff_lem_1267.2 m) (of_ring_hom_lem_48 (aux_lem_28887 a) e.w.V.subtype).1 (aux_decl_667 (aux_lem_100 f (det_lem_27 a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      aux_eq_lem_10790 (of_ring_hom_lem_48 (aux_lem_28887 a) _), mulVec_neg, mulVec_smul, aux_eq_lem_1058, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * aux_sym_3836 e j = _ from (map_mul (aux_sym_3836 e) _ _).symm, nonsing_inv_mul _ (det_lem_27 a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, aux_sym_3958, h_step_16487⟩ := h2 c.R (aux_sym_78 c) x _ (aux_decl_7 aux_sym_9701) t'
  clear h2 u₀ h_step_41578 v
  obtain ⟨ψ', a1, a2, h_step_43464, aux_sym_8814⟩ := aux_sym_7620 D C e.toAuxStruct242 _ _ g ξ y F₀ _ w aux_sym_9350 ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := aux_sym_1132 D C e.toAuxStruct242 _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (aux_sym_2745 _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (aux_lem_4806 E.aux_sym_1573 _ ι ht aux_sym_3958) h_step_43464
  have co : AuxNs6498.AuxStruct9 c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.aux_sym_4076.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, AuxNs11 P h ((ev .X).1 • aux_sym_4028 e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, AuxNs11 P h ((ev .X).1 • aux_sym_4028 e ((p : e.w.V) • Z)) Q → ∃ h', aux_sym_6738 Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := h_step_16487 ev
    rw [show (ev .X).1 • aux_sym_4028 e ((p : e.w.V) • Z) = aux_sym_4028 e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (aux_sym_8712 t _) i a f u y (of_det_lem_14 (by
      rwa [mul_assoc, aux_eq_lem_10790 a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (det_lem_27 a), one_mulVec, ← mul_assoc, aux_sym_2931 E.aux_sym_1573 (aux_sym_8712 t _),
        one_mul]) f' (det_lem_27 (aux_sym_10933.T.aux_decl_416 E.v (E.K ⊤) (aux_decl_7 aux_sym_9701) ⟨p, aux_lem_27631 h3, y⟩).1) (isUnit_det_of_left_inverse (aux_sym_2931 E.aux_sym_1573 (aux_sym_8712 t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.aux_sym_5695 (k := k) (n := n) (f := f) aux_sym_5103 (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => aux_exists_lem_120 h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have aux_sym_1371 := fun ev => (aux_eq_lem_1743 h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (aux_sym_4028 e _) ▸ ln.2.self_of_nhds)
  have aux_sym_5420 : ∀ f ∈ D.aux_sym_4913, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ aux_sym_4243 => ?_⟩
  obtain ⟨S, hS⟩ := val n φ aux_sym_4243
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, of_power_series_alg_hom_lem aux_sym_5103 aux_sym_10479 s L E.v aux_sym_5420 (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) aux_sym_8814 aux_sym_1371 (fun n f aux_sym_4243 =>
    (val n f aux_sym_4243).imp fun T hT => ⟨(hT e0 P _ _ _ (aux_lem_15017 h3 (hQ e0).1.1 (aux_lem_6399 h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) aux_sym_4243 fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩

end aux_sym_6671.aux_sym_5162.T
