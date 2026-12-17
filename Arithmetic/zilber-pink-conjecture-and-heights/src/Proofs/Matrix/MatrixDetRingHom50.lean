import Proofs.MvPolynomial.MvpolyMatrixDet194
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962
open Matrix Complex Filter Topology AuxNs1657 AuxNs3862
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_8275 aux_sym_10662 aux_sym_324 aux_sym_9938 aux_eq_lem_10405)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_5591)
open MvpolyMatrixNs20 (aux_lem_11087 of_complex_lem_678 of_complex_lem_712 aux_lem_12434)
def auxDef_10698 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D), ∃ (C : D.AuxNs171) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AuxStruct50 M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.AuxNs1714 σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.aux_sym_733 c (w 3) (C.θ 3) (C.θ 3)
namespace AuxNs5054
variable {D : AuxStruct54} {K : AuxStruct76 D} {Y : aux_sym_9860 D} {N w : ℕ} {x y : aux_sym_3583 D.n ℝ} {c d : aux_sym_8668 D} {f g : aux_sym_6710 D} {ζ : ℂ} {e : aux_sym_5046 D.n ℝ}
  {u v : ℕ → aux_sym_5046 D.n ℤ} (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) (it : auxDef_4442) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (c2 : F.aux_sym_2246) (un : auxDef_10752) (aux_sym_9982 : AuxStruct23.auxDef_13616)
theorem aux_sym_5404 (Y : aux_sym_9860 D) : AuxStruct50 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem aux_lem_630 {κ : Type} {a b : κ → ℂ} : aux_sym_5591 a b → aux_sym_5591 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem aux_lem_5831 {κ : Type} {a b c : κ → ℂ} : aux_sym_5591 a b → aux_sym_5591 b c → aux_sym_5591 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include aux_sym_7353
include it in
theorem move (aux_sym_4565 : auxDef_10205) (aux_sym_10261 : matrixNhdsIUnionDef) (j : K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3)) (T : aux_sym_953 c.σ (K.aux_sym_733 · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → aux_sym_6710 D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.aux_sym_4913 ∧ aux_sym_9784 D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y = x ∧ K.aux_sym_733 d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, aux_sym_8407, -, h_step_37139, -, -, i⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := aux_sym_4565 D K _ _ _ (aux_sym_5404 Y) b _ D.X ι n F' MvpolyMatrixNs20.aux_lem_29820 (aux_sym_10261 D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', aux_sym_6438, -, aux_sym_6135, -, -, aux_sym_1912⟩ := (aux_sym_7353 D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [aux_sym_6438, a1, aux_sym_8407], aux_sym_6135.trans a2, fun l => (aux_sym_1912 _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, aux_sym_6438⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (aux_sym_7353 D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, aux_sym_8407]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => aux_lem_11087 aux_sym_7353 ((d3 _ _ _).1 (aux_sym_6438 l))
    ((it D _).2.2 _ _ MvpolyMatrixNs20.aux_lem_29820 isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ MatrixRingHomNs6.aux_sym_5811 aux_sym_7353 (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((MatrixRingHomNs6.aux_sym_1952 aux_sym_7353 (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem aux_decl_344 (a : K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : aux_sym_5591 (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.aux_sym_5807 3, c.y' = aux_sym_47 δ x :=
  (aux_sym_5404 Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (aux_lem_5831 b (aux_lem_630 (of_complex_lem_712 aux_sym_7353 a)))
include cn c2
include un in
theorem aux_sym_1626 (he : submoduleDef_111 D e) (a : K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.aux_sym_733 d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (aux_sym_7858 : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, aux_sym_8407, aux_sym_6691, -, aux_sym_9087⟩ := un D K _ _ _ (aux_sym_5404 Y) e c d _ he a e1 aux_sym_7858 b
  obtain rfl := aux_decl_202 c2 aux_sym_8407 c.ok.1 (aux_sym_6691.symm.trans e2)
  exact aux_lem_11087 aux_sym_7353 ((aux_sym_9087 j f g).1 h) (fun x m => by rw [aux_sym_2962.K.aux_eq_lem_1690, L.aux_eq_lem_9070, aux_sym_2962.K.aux_lem_31686 cn m]) fun _ _ => rfl
include it aux_sym_6198
theorem aux_sym_6015 (aux_sym_3759 : 0 < N) (aux_sym_5246 : 3 ∣ N) (h : aux_sym_7954 K Y ζ d v) {A γ β} (m : γ ∈ D.aux_sym_5807 3) (m' : β ∈ D.aux_sym_5807 3) (a : aux_sym_1065 K Y d N 1 1 A 1)
    (b : aux_sym_1065 K Y d N 1 γ A β) : aux_sym_3395 (ZMod N) (v N) * aux_sym_3395 (ZMod N) γ.1 = aux_sym_3395 (ZMod N) β.1 * aux_sym_3395 (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.aux_sym_3262 N aux_sym_3759 aux_sym_5246
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := aux_sym_294 cn aux_sym_3759 aux_sym_5246 (one_mem _) (a.r aux_sym_7353 it aux_sym_6198 aux_sym_3759 aux_sym_5246 (one_mem _) (one_mem _) (p2.aux_sym_62 cn aux_sym_7353 aux_sym_3759 aux_sym_5246 (aux_lem_14198 (h.wr N aux_sym_3759).1) p1))
  obtain ⟨β', aux_sym_1323, aux_sym_1492⟩ := l γ m
  rw [aux_sym_1492.1, aux_decl_321 cn c2 aux_sym_3759 aux_sym_5246 m' aux_sym_1323 d.ok.1 (b.det cn aux_sym_7353 it aux_sym_6198 aux_sym_3759 aux_sym_5246 m) (b.r aux_sym_7353 it aux_sym_6198 aux_sym_3759 aux_sym_5246 m' aux_sym_1323 aux_sym_1492.2 _ d.ok.1)]
include aux_sym_9982
theorem aux_sym_8751 (el : nhdsNormExpDef) (aux_sym_8265 : auxDef_9343) (hk : auxDef_11297) (mk : aux_sym_2206) (he : submoduleDef_111 D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : aux_sym_8668 D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → aux_sym_953 c.σ (K.aux_sym_733 · (Y.w 3) (Y.η 3) (Y.η 3)) → AuxStruct77 K Y (N₀ * M) c → ∃ u, aux_sym_7954 K Y ζ c u ∧ aux_sym_2711 M (u M) 1 := by
  obtain ⟨N₀, aux_sym_3759, H⟩ := mk D e he
  refine ⟨N₀, aux_sym_3759, fun M c M0 aux_sym_7414 z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (aux_sym_5404 Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', aux_sym_9784 D (Y.w N) f → D.AuxStruct153 N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.aux_sym_5807 3, ∀ β,
      ν N (aux_sym_5088 γ) = aux_sym_5088 β → K.J c (Y.w N) (aux_sym_10665.aux_sym_120 D γ (Y.w N) f) (aux_sym_10665.aux_sym_120 D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, MvpolyMatrixNs20.aux_eq_lem_9126, MvpolyMatrixNs20.aux_eq_lem_9126] at this
  have aux_sym_4826 : ∀ N, 0 < N → 3 ∣ N → ∀ A B, aux_sym_1065 K Y c N A 1 B 1 → ∀ γ ∈ D.aux_sym_5807 3, ∀ β ∈ D.aux_sym_5807 3, ν N (aux_sym_5088 γ) = aux_sym_5088 β → aux_sym_1065 K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => aux_lem_11087 aux_sym_7353 (nu N a b _ _ (MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 a (aux_sym_4243 aux_sym_6198 a b (one_mem _) A l) m).2
      (aux_sym_4243 aux_sym_6198 a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [aux_eq_lem_565 cn m q, one_mul]) fun x q => by rw [aux_eq_lem_565 cn m' q, one_mul]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := H M ν M0 aux_sym_7414 t fun γ m => by
    have a := mul_pos aux_sym_3759 M0
    have b := aux_sym_7414.mul_left N₀
    obtain ⟨τ, h_step_23458, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_1065 K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      aux_lem_11087 aux_sym_7353 (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := (t.int _ a b γ m).1
    have := aux_decl_321 cn c2 a b m aux_sym_8407 c.ok.1 ((q γ m).det cn aux_sym_7353 it aux_sym_6198 a b m)
      ((q γ m).r aux_sym_7353 it aux_sym_6198 a b m aux_sym_8407 (aux_sym_4826 _ a b _ _ (q 1 (one_mem _)) γ m β aux_sym_8407 aux_sym_6691) _ c.ok.1)
    exact ⟨β * γ⁻¹, aux_lem_24660 (mul_mem aux_sym_8407 (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, aux_sym_6691]⟩
  have wr : ∀ N, 0 < N → aux_sym_9497 (aux_sym_3395 (ZMod N) (u N)) := fun N a => aux_iff_lem_1460.2 ⟨(aux_sym_10939 N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((aux_iff_lem_1224.1 k).trans (map_one _)))), (aux_sym_10939 N a).1⟩
  refine ⟨u, ⟨z, G.1, aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 (aux_sym_8753 3 M M0 aux_sym_7414)).trans (aux_decl_44 aux_sym_7414 (aux_iff_lem_1224.1 u1))), aux_sym_8753, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.aux_sym_5807 3, ∀ β, ν N (aux_sym_5088 γ) = aux_sym_5088 β → aux_sym_3395 (ZMod N) (u N) * aux_sym_3395 (ZMod N) γ.1 = aux_sym_3395 (ZMod N) β.1 * aux_sym_3395 (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact aux_iff_lem_1224.1 ((aux_sym_10939 N a).2.2 γ m β b i)
  have aux_sym_1305 := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.AuxStruct153 N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (aux_sym_8265 D K _ _ _ (aux_sym_5404 Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 a (aux_sym_1305 i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have aux_sym_9946 := aux_sym_10111 b m
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := (t.int N a b γ aux_sym_9946).1
    have := aux_sym_7617 it p.1 (((aux_sym_6198 D).2.2 γ _ _ (aux_lem_7335 m)).1 p.1) c.ok.1 ((Ab.nhds_iff_lem K aux_sym_7353 q).1 (aux_lem_11087 aux_sym_7353 (nu N a b _ _ p (aux_sym_1305 i) q γ aux_sym_9946 β aux_sym_6691)
      (fun _ _ => rfl) fun x r => aux_lem_12434 cn (aux_sym_1305 i) (aux_lem_24660 aux_sym_8407 ((aux_lem_14198 (wr N a).1).mul_right_cancel (by
        rw [← cg γ aux_sym_9946 β aux_sym_6691, aux_sym_8451 m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_lem_7335 m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := aux_decl_68 a b f1
  have p : aux_sym_1065 K Y c N A 1 1 1 := fun l => aux_lem_11087 aux_sym_7353 (f2 l) (fun x q => by rw [aux_eq_lem_3312 cn a b (one_mem _) q, hA x q])
    fun x q => by rw [aux_eq_lem_3312 cn a b (one_mem _) q, one_mulVec]
  have q := aux_sym_4826 N a b _ _ ((p.aux_sym_5933 cn aux_sym_7353 it aux_sym_6198 a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, aux_sym_8244⟩ := (t.int N a b β m).2
  have r : aux_sym_3395 (ZMod N) (δ * β).1 = aux_sym_3395 (ZMod N) β.1 := by rw [Units.val_mul, map_mul, aux_sym_8451 g2, one_mul]
  have m' := mul_mem (aux_sym_10111 b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ aux_sym_8244, fun l => aux_lem_11087 aux_sym_7353 (q γ g1 _ m' aux_sym_8244 l) (fun _ _ => rfl) fun x hx => by rw [eq_of_zmod_lem_64 cn a b m' m r hx]⟩

include aux_sym_822 un
theorem aux_lem_32441 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2926 : MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (aux_sym_4565 : auxDef_10205) (aux_sym_10261 : matrixNhdsIUnionDef) (nm : AuxNs6120) (aux_sym_4629 : ringHomComplexDef_53) (aux_sym_8265 : auxDef_9343)
    (hk : auxDef_11297) (mk : aux_sym_2206) : auxDef_10698 := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, aux_sym_10896, -⟩ := aux_sym_2 D
  obtain ⟨N₁, ι, _, γ, n1, h_step_37974, aux_sym_7755⟩ := aux_sym_7989 aux_sym_10256 aux_sym_2926 aux_sym_2 aux_sym_8116 D
  choose N₀ n0 X using fun ζ => aux_sym_8751 (K := K) (Y := Y) (ζ := ζ) cn aux_sym_7353 it aux_sym_6198 c2 aux_sym_9982 el aux_sym_8265 hk mk he
  choose! ξ h_step_22741 h_step_111 using aux_sym_4629 D K Y
  obtain ⟨h_step_42203, aux_sym_7014, aux_sym_619⟩ := aux_sym_168 (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [h_step_22741 _ (mul_pos (n0 0) three_pos), (aux_sym_10896 _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = h_step_42203) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ h_step_42203 = h_step_42203 ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨h_step_42203, fun _ => rfl, fun _ => ⟨aux_sym_7014, fun σ k => ⟨k, h ▸ aux_sym_619 σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := aux_sym_168 {h_step_42203, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [aux_sym_7014, h_step_22741 _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ aux_sym_2634 aux_sym_6603 using hz
  obtain rfl := aux_sym_2634 3 rfl
  have tt : ∀ {σ N}, aux_sym_953 σ (AuxStruct77 K Y N) → aux_sym_953 σ (K.aux_sym_733 · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have aux_sym_9697 : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ aux_sym_7954 K Y (ζ 3) c u ∧ aux_sym_2711 M (u M) 1 ∧
      aux_sym_5591 (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := h_step_111 _ (mul_pos (n0 0) a) σ ((aux_sym_6603 M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, aux_sym_8753⟩ := X 0 M c a b (map_zero _) (fun i j => aux_sym_619 _ ((aux_sym_6603 M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have aux_sym_1305 := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((aux_sym_6603 M a).2 _ s).1 }, aux_sym_8753, aux_lem_630 (aux_lem_5831 ⟨t, t0, rfl⟩ (of_complex_lem_712 aux_sym_7353 (θ' := fun x => t • Y.η M x)
      fun i => aux_lem_11087 aux_sym_7353 (p 1 (one_mem _) i) (fun x q => aux_lem_12434 cn (aux_sym_1305 i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (aux_lem_12434 cn (aux_sym_1305 i) (one_mem _) q)))⟩
  have aux_sym_9228 : ∀ {c d u v} M, 0 < M → 3 ∣ M → aux_sym_7954 K Y (ζ 3) c u → aux_sym_7954 K Y (ζ 3) d v → ∀ A (β : ι → aux_sym_5527 D.n), aux_sym_1065 K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.aux_sym_5807 3 ∧ aux_sym_3505 K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ aux_sym_1065 K Y d _ 1 (γ i) A (β i)) → aux_sym_2711 M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      aux_iff_lem_1224.2 (((aux_iff_lem_1224.1 (p.co M _ a' (dvd_mul_left _ _))).trans (aux_iff_lem_1224.1 (aux_sym_7755 M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        aux_sym_6015 cn aux_sym_7353 it aux_sym_6198 c2 a' (b.mul_left _) q (h_step_37974 i) (s i).1 r (s i).2.2⟩))).trans (aux_iff_lem_1224.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have aux_sym_7836 : ∀ {c u} N, 0 < N → 3 ∣ N → aux_sym_7954 K Y (ζ 3) c u → ∃ A, ∃ β : ι → aux_sym_5527 D.n, aux_sym_1065 K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.aux_sym_5807 3 ∧ aux_sym_3505 K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.aux_sym_3262 N a b
    choose β hβ using fun i => l _ (h_step_37974 i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.aux_sym_62 cn aux_sym_7353 a b (aux_lem_14198 (p.wr N a).1) k.1, hβ⟩
  have aux_sym_605 : ∀ {c u}, c.σ = .refl ℂ → aux_sym_7954 K Y (ζ 3) c u → ∃ δ ∈ D.aux_sym_5807 3, c.y' = aux_sym_47 δ c.y ∧ ∀ N, 0 < N → aux_sym_2711 N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := aux_decl_344 aux_sym_7353 p.aux_sym_4775 c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, aux_sym_7858, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn aux_sym_822 aux_sym_7353 it aux_sym_6198 el c d1 c.ok.1
        fun _ _ => aux_iff_lem_1224.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := aux_sym_7836 _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => aux_sym_1626 (f := f) (g := g) cn aux_sym_7353 c2 un he q.aux_sym_4775 p.aux_sym_4775 (s.trans e1.symm) e2.symm (d2.trans aux_sym_7858.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 (p.co N _ a' (dvd_mul_left _ _))).trans (aux_decl_44 (dvd_mul_left _ _) (aux_iff_lem_1224.1
        (aux_sym_9228 _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have aux_sym_7009 : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → aux_sym_7954 K Y (ζ 3) c u → aux_sym_7954 K Y (ζ 3) d v → aux_sym_2711 M (v M) (u M) →
      aux_sym_5591 (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := p.aux_decl_130 cn aux_sym_7353 it aux_sym_6198
    obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_sym_6145.mul aux_sym_7353 q (t.trans aux_sym_5959.symm)
    obtain ⟨δ, d1, d2, d3⟩ := aux_sym_605 (by rw [aux_sym_7167, aux_sym_7635, s]; exact c.σ.symm_trans_self) aux_sym_5151
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, aux_lem_24660 d1 (by
      rw [← aux_iff_lem_1224.1 (d3 M a), map_mul, aux_iff_lem_1224.1 k, mul_eq_one_comm.1 (aux_sym_8537 M a)]), by rw [← aux_sym_725, d2, aux_sym_4350, aux_sym_4725]⟩
  choose! 𝒯 h_step_12787 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ aux_sym_7954 K Y (ζ 3) c u,
    fun M a b => ⟨(h_step_12787 M a b).1, (aux_sym_6603 M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (aux_iff_lem_1460.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, aux_sym_838, aux_sym_2364, -⟩ := aux_sym_9697 M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, aux_sym_838⟩, aux_sym_2364⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_9697 M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, aux_lem_5831 aux_sym_7726 (aux_sym_7009 M a b p1.symm p2.symm aux_sym_838 q (aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 k).trans (aux_iff_lem_1224.1 aux_sym_2364).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact aux_sym_605 s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := aux_sym_9697 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn aux_sym_822 aux_sym_7353 it aux_sym_6198 el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := p.aux_decl_130 cn aux_sym_7353 it aux_sym_6198
    exact ⟨v, ⟨d, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩, fun N a => aux_iff_lem_1224.2 (by rw [map_mul, map_one, aux_sym_8537 N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul aux_sym_7353 q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := aux_sym_7836 M a b p
    obtain ⟨A, β, r, t⟩ := aux_sym_7836 _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn aux_sym_7353 it aux_sym_6198 a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.aux_sym_5807 3)
    obtain ⟨d, d1, d2, d3, aux_sym_5663⟩ := move aux_sym_7353 it aux_sym_4565 aux_sym_10261 p.aux_sym_4775 (tt (h_step_111 _ (mul_pos (n0 0) three_pos) _ (aux_sym_619 _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : aux_sym_5046 _ ℂ) *ᵥ aux_sym_4233 Y M 1 x) l) fun l x => ((1 : aux_sym_5046 _ ℂ) *ᵥ aux_sym_4233 Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ aux_sym_4233 Y M 1 x) l) fun l x => (A *ᵥ aux_sym_4233 Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (aux_sym_4243 aux_sym_6198 a b o 1 l).1, (MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 a (aux_sym_4243 aux_sym_6198 a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (aux_sym_4243 aux_sym_6198 a' b' o 1 l).1, (MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 a' (aux_sym_4243 aux_sym_6198 a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (aux_sym_4243 aux_sym_6198 a' b' (h_step_37974 i) 1 l).1, (MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 a' (aux_sym_4243 aux_sym_6198 a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, aux_sym_838, -⟩ := aux_sym_9697 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := aux_decl_344 aux_sym_7353 d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact of_complex_lem_712 aux_sym_7353 aux_sym_838.aux_sym_4775)
    obtain ⟨n, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn aux_sym_822 aux_sym_7353 it aux_sym_6198 el c e1 c₁.ok.2.1
      fun _ _ => aux_iff_lem_1224.2 rfl
    obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_sym_838.mul aux_sym_7353 aux_sym_9878 aux_sym_1186
    replace aux_sym_7167 : j.σ = c.σ := by rw [aux_sym_7167, aux_sym_6544, p1]; rfl
    replace aux_sym_725 : d.y' = j.y' := e2.trans (aux_sym_725.trans aux_sym_9071).symm
    have k := fun {f g} => aux_sym_1626 (f := f) (g := g) cn aux_sym_7353 c2 un he aux_sym_5151.aux_sym_4775 d3 (d1.trans aux_sym_7167.symm) (d2.trans (aux_sym_4350.trans p2).symm) aux_sym_725
      (Y.bs _ a' b').1
    have q := aux_iff_lem_1224.1 (aux_sym_9228 M a b p aux_sym_5151 A β (fun l => k (aux_sym_5663 (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (aux_sym_5663 (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, aux_sym_7167, aux_sym_4350.trans p2, rfl, aux_sym_5151⟩, aux_iff_lem_1224.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, aux_sym_7635, aux_sym_4725, rfl, aux_sym_5959⟩ aux_sym_6145
    obtain ⟨s, s0, s1⟩ := aux_sym_7009 M a b (aux_sym_7635.trans aux_sym_7167.symm) (aux_sym_4725.trans (aux_sym_4350.trans p2).symm) aux_sym_5151 aux_sym_5959 (aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 aux_sym_6145).trans q))
    have := of_complex_lem_712 aux_sym_7353 (θ := fun x => (1 : aux_sym_5046 _ ℂ) *ᵥ aux_sym_4233 Y M 1 x) (θ' := fun x => A₀ *ᵥ aux_sym_4233 Y M 1 x) fun l => aux_sym_5663 (.inl l)
    simp only [one_mulVec, aux_eq_lem_3312 cn a b (one_mem _) d.ok.1, aux_eq_lem_3312 cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, aux_sym_725] at this
    exact aux_lem_5831 (aux_lem_630 this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.aux_sym_4775⟩
omit cn aux_sym_822 aux_sym_7353 it aux_sym_6198 c2 un aux_sym_9982 in
theorem aux_decl_273 (ch : auxDef_8715) (h : auxDef_10698) : auxDef_12067 := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end AuxNs5054
end aux_sym_6671.aux_sym_2962
