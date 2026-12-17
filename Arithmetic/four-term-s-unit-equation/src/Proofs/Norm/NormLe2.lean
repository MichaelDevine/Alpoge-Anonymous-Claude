import Proofs.Norm.NormListDefs

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_4509
open aux_sym_5167.AuxNs3564

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t
variable {C : aux_sym_190 K t} {μ π a δ s w b c r n Q : aux_sym_3833 K t} (N : aux_sym_4509 C μ π a δ s w b c r n Q)
include N

theorem aux_decl_21 {j₀ : aux_sym_3833 K t} (c₀ : aux_sym_10149 j₀) (h₀ : aux_sym_6 (C.p - j₀ * C.x * C.z) ≤ aux_sym_6 (μ ^ 2)) : ∃ e k l g L : aux_sym_3833 K t,
    aux_sym_10149 e ∧ aux_sym_10149 k ∧ aux_sym_10149 l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ aux_sym_6 L ≤ max (aux_sym_6 (μ ^ 2)) (aux_sym_6 ((π ^ 2) ^ 2 * μ)) ∧
    aux_sym_6 (g ^ 2) ≤ aux_sym_6 L ∧ aux_sym_6 (e ^ 2 + μ) ≤ aux_sym_6 L ∧ aux_sym_6 (μ * π ^ 2 + e ^ 3) ≤ aux_sym_6 L := by
  have := N.aux_sym_7356; have := N.aux_sym_8744; have := N.aux_sym_3453; have := N.aux_sym_4323; have := N.cc; have := N.aux_sym_3044; have := N.aux_sym_1713; have aux_sym_883 := N.aux_sym_883
  have := N.ga; have := N.aux_sym_6028; have := C.aux_sym_5889; have := C.aux_sym_9587; have := C.gp
  have hμ := N.hμ
  have hE : aux_sym_6 (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg aux_sym_6 (by ring)).trans_lt (aux_lt_lem_234 (aux_lt_lem_234 N.hs
    ((aux_le_lem_6500 2 T).trans_lt (by rw [C.aux_sym_6544]; norm_num))) ((aux_le_lem_6500 π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, aux_sym_3549, cl, ne, aux_sym_2375, aux_sym_1545, ho⟩ := C.aux_ne_zero_lem_959 (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) aux_sym_883
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := AuxStruct114.aux_eq_zero_lem_1425 (R.aux_sym_2812 v) (N.aux_sym_4713 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.aux_sym_6863 R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace aux_sym_2375 := aux_sym_2375.trans_lt hE
  replace aux_sym_1545 := aux_sym_1545.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have aux_sym_1876 : aux_sym_4202 2 g := by rw [← hg]; gg
  have aux_sym_6568 : aux_sym_6 g < 1 := hg ▸ aux_lt_lem_538 hE (aux_lt_lem_234 (aux_lt_lem_234 ((aux_le_lem_6500 _ _).trans_lt ne) ((aux_le_lem_6500 _ _).trans_lt aux_sym_2375))
    ((aux_le_lem_6500 _ _).trans_lt aux_sym_1545))
  have sp : ∀ {x : aux_sym_3833 K t} (m : ℕ), aux_sym_6 x < 1 → aux_sym_6 (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg aux_sym_6 (pow_succ _ m)).trans_lt ((aux_le_lem_6008 _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := aux_lem_11678 (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := aux_lem_11678 (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, aux_sym_9065, eL⟩ := aux_lem_11678 L1 L2
  rw [e1, e2] at eL
  have aux_sym_8407 := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have aux_sym_6691 := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have aux_sym_5404 := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have aux_sym_9087 := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, aux_sym_3549, cl, hg, le_of_not_gt fun hL => ?_, aux_sym_8407, aux_sym_6691, aux_sym_9087⟩
  have aux_sym_7517 : aux_sym_6 L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 aux_sym_6568) (aux_lt_lem_234 (sp 1 ne) hμ)) (max_lt
    (aux_lt_lem_234 (aux_lt_lem_234 (aux_lt_lem_234 (sp 1 aux_sym_2375) (sp 1 aux_sym_1545)) (sp 3 N.small)) ((aux_le_lem_6500 _ _).trans_lt hμ))
    (aux_lt_lem_234 ((aux_le_lem_6500 _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, aux_sym_1371, rfl⟩ := aux_sym_9065.aux_sym_196 two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, aux_sym_1112⟩ := max_lt_iff.1 hL
  have p0 := (aux_sym_3290 _).trans_lt m1
  have aux_sym_3129 := aux_ne_zero_lem_888 p0
  have ny : aux_sym_6 y < 1 := (aux_lt_lem_31 (g := 1) (by rwa [one_pow, aux_eq_lem_4886])).trans_eq aux_eq_lem_4886
  obtain ⟨G, rfl, -, h_step_19571⟩ := aux_sym_1371.aux_sym_148 (aux_le_lem_3800 two_ne_zero aux_sym_8407)
  replace aux_sym_1876 := h_step_19571 2 aux_sym_1876
  obtain ⟨i, h4, ci, -⟩ := aux_sym_9065.aux_sym_148 aux_sym_6691
  obtain ⟨j, h5, aux_sym_4629, -⟩ := aux_sym_9065.aux_sym_148 aux_sym_5404
  obtain ⟨x, hx, aux_sym_822, -⟩ := aux_sym_9065.aux_sym_148 aux_sym_9087
  replace ci := ci (by cn)
  replace aux_sym_4629 := aux_sym_4629 (by cn)
  replace aux_sym_822 := aux_sym_822 (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, aux_sym_4202 3 y₀ ∧ aux_sym_4202 3 y₁ ∧
      aux_sym_6 (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < aux_sym_6 (y ^ 2) ∧ aux_sym_6 (e ^ 4) < aux_sym_6 (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) p0
    have f := fun {z : aux_sym_3833 K t} (h : aux_sym_6 z < 1) => (hψ _).2 (aux_sym_9065.aux_sym_117 aux_sym_3129 h)
    have g1 := f N.hπ
    have g2 := f ne
    have aux_sym_8244 := f aux_sym_2375
    have aux_sym_10718 := f aux_sym_1545
    have aux_sym_1654 := f N.small
    have aux_sym_4651 := f ny
    have aux_sym_421 := (hψ _).2 (aux_lt_lem_277 (aux_lt_lem_31 m1) le_rfl)
    have aux_sym_9160 := (hψ _).2 m1
    have aux_sym_712 := (hψ _).2 (aux_lt_lem_277 (aux_lt_lem_31 m1) (aux_lt_lem_31 hn).le)
    have aux_sym_8560 := (hψ _).2 hn
    have aux_sym_2047 := (hψ _).2 aux_sym_1112
    have aux_sym_8704 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have aux_sym_6438 := congrArg ψ h4
    have aux_sym_6135 := congrArg ψ h5
    have aux_sym_1912 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have aux_sym_10581 := congrArg ψ N.hd
    have aux_sym_6807 := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421 aux_sym_9160 aux_sym_712 aux_sym_8560 aux_sym_2047 aux_sym_8704 a0 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * aux_sym_9160
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * aux_sym_6438 + ψ e * ψ i * g2 - ψ y * ψ i * aux_sym_421 + aux_sym_9160⟩
    linear_combination ψ j₀ * aux_eq_lem_14479 two a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 rfl aux_sym_6807 g1 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421 aux_sym_9160 aux_sym_712 aux_sym_8560 aux_sym_2047 + ψ Q ^ 4 * aux_sym_8704
  obtain ⟨u, u', aux_sym_9835, h_step_5191, e2⟩ := N.aux_eq_lem_14162 (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) aux_sym_9065 m1 aux_sym_1112 (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) (aux_sym_10510 (pow_ne_zero 2 aux_sym_3129))
      have g1 := (hψ _).2 (aux_lt_lem_277 he (aux_lem_11114 hW.le (aux_le_lem_6500 (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (aux_lt_lem_277 m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, aux_sym_2141, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.aux_sym_5848 [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.aux_sym_7356, aux_sym_1876, aux_sym_9835, h_step_5191⟩ aux_sym_9065 m1 g₀ g₁ hW
  choose d hd aux_sym_7858 aux_sym_755 aux_sym_6595 using fun v => AuxStruct114.aux_decl_112 (R.aux_sym_2812 v) (N.aux_sym_4713 R v) (aux_sym_22.aux_sym_135 ci v) (aux_sym_22.aux_sym_135 aux_sym_4629 v) (aux_sym_22.aux_sym_135 aux_sym_822 v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.aux_sym_5381, N.aux_sym_10513, N.aux_sym_8374] at a1
      rwa [mul_right_cancel₀ (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.aux_sym_5381] at this)
  have hG' : R.aux_sym_8606 2 fun v => R.ρ v G := hG
  have hu1 : R.aux_sym_8606 3 fun v => R.ρ v u := hu
  have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
  have o' : R.aux_sym_8606 0 fun _ => 1 := (aux_sym_22.aux_sym_8606.aux_decl_458 aux_sym_10149.aux_sym_62).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := aux_sym_22.aux_eq_lem_1409 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o aux_sym_2141 hd 1 0 (by aux_sym_1573 o)
    (fun v d b => AuxStruct114.aux_eq_lem_2099 d b)
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by aux_sym_1573 o) fun v => by c2 (R.G v).two, aux_sym_6595 v)
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by aux_sym_1573 o)
      fun v => by c2 (R.G v).two, aux_sym_755 v)
  obtain ⟨d1, c1, f1⟩ := ci.aux_sym_196 two_pos
  obtain ⟨d2, h_step_50428, f2⟩ := cd.aux_sym_196 two_pos
  obtain ⟨d3, aux_sym_10146, aux_sym_2616⟩ := (cd.add aux_sym_4629).aux_sym_196 two_pos
  have h_step_2443 := ho y G d1 d2 d3 aux_sym_1371 (left_ne_zero_of_mul (pow_two y ▸ aux_sym_3129)) hg c1 h_step_50428 aux_sym_10146 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) aux_sym_2616
    have aux_sym_6438 := aux_sym_755 v
    rw [hd' v] at aux_sym_6438
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 aux_sym_6438 ⊢
    exact sub_eq_zero.2 ((R.G v).aux_sym_58 (by
      c2 (R.G v).two, aux_sym_6438 + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.aux_sym_6863 R v)))
  have aux_sym_6438 : R.ρ R.root G ^ 2 = _ := aux_sym_755 R.root
  rw [R.z h_step_2443, zero_pow two_ne_zero] at aux_sym_6438
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := AuxStruct114.aux_eq_zero_lem_1425 (R.aux_sym_2812 _) (N.aux_sym_4713 R _) (aux_sym_22.aux_sym_135 ci _) (hd _) (add_mem (hd _) (aux_sym_22.aux_sym_135 aux_sym_4629 _)) aux_sym_6438.symm
  rw [aux_sym_619, zero_add] at aux_sym_2634
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 (sp 1 h_step_2443)
  · rw [h4]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 (R.fld_625 _ ci _ aux_sym_7014)
  · rw [h5]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 (R.fld_625 _ aux_sym_4629 _ aux_sym_2634)
  · rw [hx]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 (R.fld_625 _ aux_sym_822 _ (aux_sym_7858 R.root))

end aux_sym_5167.AuxNs1900.aux_sym_4509
