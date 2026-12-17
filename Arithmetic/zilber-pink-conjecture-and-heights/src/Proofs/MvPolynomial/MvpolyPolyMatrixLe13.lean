import Proofs.MvPolynomial.MvpolyMatrixFinrankIff3
import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule67

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open AuxNs1671 aux_sym_6671 aux_sym_6671.L AuxNs1671.AuxNs6218 aux_sym_9078.F AuxNs1671.AuxNs576 MvPolynomial Module Matrix
open aux_sym_9078 (aux_sym_5591)
open aux_sym_4729 (aux_sym_6058 aux_sym_1701 aux_sym_2788 aux_sym_8270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_le_lem_8715 (x : AuxStruct44) (aux_sym_9828 : aux_sym_2902.auxDef_11408) {D : AuxStruct54} {c N' : ℕ} (hN : ∀ (U V : aux_sym_5898 D.n) y, D.aux_sym_5787 U y → D.aux_sym_5787 V y → D.aux_sym_5787 (U ⊔ V) y →
    (∃ n ≤ c, D.AuxNs313 U n) → (∃ n ≤ c, D.AuxNs313 V n) → ∃ n ≤ N', D.AuxNs313 (U ⊔ V) n) {U : aux_sym_5898 D.n} {y y' t} (h : D.aux_sym_5787 U y)
    (s : D.aux_sym_179 U y ⊆ D.aux_sym_179 (D.aux_decl_364 y) y) (w : y' ∈ D.aux_sym_179 U y) (p : aux_sym_2902.AuxNs2409 D U t y') (aux_sym_9054 : ∃ n ≤ c, D.AuxNs313 U n) (aux_sym_10448 : H.aux_sym_270 D y' c) :
    ∃ V, D.aux_sym_5787 V y ∧ D.aux_sym_179 V y ⊆ D.aux_sym_179 (D.aux_decl_364 y) y ∧ D.aux_sym_5355 U y < D.aux_sym_5355 V y ∧ ∃ n ≤ N', D.AuxNs313 V n := by
  obtain ⟨V, m, v0, v1, v2, v3, aux_sym_5719⟩ := aux_sym_10448
  have h' := aux_lem_1286 h w
  have nm := aux_lem_4423 (aux_lem_32166 h.1)
  have am := ((x.aux_sym_9088 D _ y).1 (aux_lem_32166 h.1)).1 y' (s w)
  have aux_sym_10539 : V ≤ D.aux_decl_364 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.aux_sym_5787 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, aux_sym_8407, b', aux_sym_6691, rfl⟩ := Submodule.mem_sup.1 hb
      rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b aux_sym_8407) (neg_mem (aux_mem_lem_2429 h' b' (v2 aux_sym_6691) a a1))))
        (add_mem (Submodule.mem_sup_left (aux_mem_lem_2429 h' a' (v2 a2) b aux_sym_8407)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' aux_sym_6691)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [aux_eq_lem_16176, mulVec_add, aux_eq_lem_6613]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.aux_sym_5787 (U ⊔ V) y := aux_lem_1286 k ⟨h.1, aux_sym_2070.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', aux_subset_lem_134 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k aux_sym_9054 ⟨m, by exact_mod_cast aux_sym_5719, v3⟩⟩
  · obtain ⟨a, a1, b, aux_sym_8407, rfl⟩ := Submodule.mem_sup.1 (aux_eq_lem_6613.le hz.1)
    rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (aux_le_lem_10185 h nm (aux_le_lem_10471 x h nm s) ⟨aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 a a1), _, rfl⟩)
      (aux_sym_10238 nm.2.2 _ (aux_sym_10238 nm.2.2 b (aux_sym_2070.2 aux_sym_10539 aux_sym_8407)))
  · have e := ((x.aux_sym_5791 D U y' h').2.1 _ k (aux_subset_lem_219 le_sup_left)).2 (((aux_le_lem_1167 k' w.1).trans le).trans (aux_le_lem_1167 h' h.1))
    have aux_sym_7407 := ((x.aux_sym_5655 D V y').2 v1).2.2 U y' h' ((aux_subset_lem_219 le_sup_right).trans e.ge)
    have aux_sym_6077 := aux_iff_lem_1823.1 ((((aux_sym_9828 D).2 y' w.1).1 _).2 (p.2 _ p.1 (aux_sym_6513 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := aux_sym_10238 (W := ⊥) (fun a ha => p.2 a (aux_sym_7407 ha) (aux_sym_6077 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← aux_eq_lem_12914 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem aux_lem_30134 {D : AuxStruct54} {R R' : ℕ} (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem aux_lem_4814 {g : ℕ} {B : AuxNs6218 g} {R R' : ℕ} (h : aux_sym_8460 B R) (l : R ≤ R') : aux_sym_8460 B R' :=
  ⟨aux_lem_30134 h.1 l, aux_lem_30134 h.2.1 l, aux_lem_30134 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem aux_lem_9220 {g M : ℕ} {a : aux_sym_6119 g M} {R R' : ℕ} (h : aux_sym_9622 a R) (l : R ≤ R') : aux_sym_9622 a R' := ⟨AuxNs893.P.aux_lem_3443 h.1 l, aux_lem_4814 h.2 l⟩
theorem aux_lem_7498 {n : ℕ} (h : 0 < n) : aux_sym_1701 n (aux_sym_9078.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, aux_sym_9078.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem aux_lem_18548 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) {S : AuxNs576} {R c c' : ℕ} (h : auxDef_12049 S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : auxDef_12049 S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 aux_sym_9867 => (h μ hμ 𝒢 g a d H t p hp a1 a2 aux_sym_9867).imp (fun ⟨k, n, y, aux_sym_2778, y2, h_step_28263⟩ => ⟨k, n, y, aux_sym_2778, y2,
    h_step_28263.trans (pow_le_pow_right₀ (by linarith [(AuxNs893.P.aux_le_lem_3008 h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨σ, q, aux_sym_8407, aux_sym_6691, m q aux_sym_5404⟩

structure aux_sym_6957 {g M : ℕ} (b : aux_sym_6119 g M) {E' E₂ : AuxStruct54} {e' : Fin b.B.aux_sym_9779.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : aux_sym_2902.auxDef_688 e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 h_step_15204 : aux_sym_9078.Lie (g + b.r))
  aux_sym_2540 : aux_sym_2832.Sub b.r
  aux_sym_993 : aux_sym_2832.AuxNs462 g b.r M aux_sym_2540
  t : aux_sym_3583 b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  aux_sym_1480 : AuxNs893.AuxNs2627 aux_sym_993 c
  sc : Sc h e₂ l 𝔮 h_step_15204 aux_sym_2540 t c
  aux_sym_1573 : AuxStruct77 b.𝔲 n l x
  q : aux_sym_2832.aux_sym_7570 𝔮 x.1
abbrev aux_sym_6957.aux_sym_9982 {g M : ℕ} {b : aux_sym_6119 g M} {E' E₂ : AuxStruct54} {e'} (h : aux_sym_2902.auxDef_688 (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : aux_sym_6957 b h e₂ R) : aux_sym_6119 g M :=
  ⟨b.r, j.aux_sym_2540, j.aux_sym_993, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem aux_sym_8829 (a : AuxStruct182) (x₀ : AuxStruct44) (y₀ : AuxStruct119) (aux_sym_3763 : aux_sym_4730.auxDef_3040) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_6281 : finrankDef_73) (sg : complexDef_334) (aux_sym_7193 : auxDef_11857)
    (aux_sym_1403 : AuxNs5269.auxDef_4306 9) (rel : AuxNs5269.subfieldComplexDef_15 9) (aux_sym_6643 : AuxNs5269.iUnionDef_5 9) (al : AuxNs5269.auxDef_11638 9) (am : aux_sym_2832.schemeFinrankDef_2 9) (aux_sym_862 : ∀ g M, AuxNs893.AuxNs34 9 g M → 3 ∣ M) : auxDef_13235 := by
  rintro aux_sym_7063 Φ S aux_sym_3843 ⟨pd, mk, aux_sym_1564, aux_sym_9830, aux_sym_5498, aux_sym_5032, fac, aux_sym_4329⟩ g M lv b fb R₀ h_step_6992
  have aux_sym_8744 := aux_sym_3843.aux_sym_8744.toAuxStruct114
  have aux_sym_4629 := y₀.conj
  have h3 := aux_sym_862 g M lv
  have M0 := lv.1
  have lF := fun x => (aux_lt_lem_777 aux_sym_8744 x).le
  obtain ⟨E', e', h, aux_sym_4639⟩ := pd _ _ R₀ h_step_6992.2.2.1 h_step_6992.2.2.2.1
  obtain ⟨E₂, e₂, h₂, h_step_43428⟩ := pd _ _ _ (aux_lem_30134 h_step_6992.2.2.2.1 (lF _)) aux_sym_4639
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at h_step_43428
  replace aux_sym_4639 := aux_lem_30134 aux_sym_4639 ((lF _).trans hR.ge)
  have aux_sym_8806 := aux_lem_9220 h_step_6992 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨aux_sym_7269, aux_sym_2561⟩ := AuxNs893.P.aux_le_lem_2319 lv aux_sym_8806.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R aux_sym_8806
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : aux_sym_6957 b h e₂ R, aux_sym_9622 (j.aux_sym_9982 h) j.c := fun j => ⟨j.aux_sym_1480, aux_lem_4814 (B := b.B.up h) ⟨aux_sym_8806.2.2.2.1, aux_sym_8806.2.2.1, aux_sym_4639, aux_sym_8806.2.2.2.2⟩ j.le⟩
  choose s2 aux_sym_3505 aux_sym_7098 aux_sym_9858 using fun j : aux_sym_6957 b h e₂ R =>
    aux_lem_32898 a x₀ aux_sym_3798 aux_sym_8424 l1 aux_sym_6281 sg aux_sym_7193 aux_sym_1403 rel aux_sym_6643 al lv h3 h₂ fb (f (j.aux_sym_9982 h)) j.aux_sym_1573.1 j.q j.aux_sym_1573.2.1 j.sc
  replace aux_sym_1403 := aux_sym_1403 g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : aux_sym_6119 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_36735 : ∀ (b : aux_sym_6119 g M) (φ : aux_sym_4940 S b), ∀ x ∈ b.B.X b.r, φ.aux_sym_251.sd x + finrank ℚ b.𝔲 = aux_sym_5355 (aux_sym_2974 b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : aux_sym_6119 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, x ∈ b.B.X b.r ∧ aux_sym_5355 (aux_sym_2974 b.𝔲 x) x = aux_sym_5355 (aux_sym_2974 b.𝔲 p) p ∧
      aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 x.1) x.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.aux_decl_311 x) = b.B.E.sd (b.B.aux_decl_311 p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.AuxNs176 c p → b.AuxNs176 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := aux_sym_2832.aux_sym_9218 a.l u
    have d := aux_sym_10111 x₀.lv _ h3 v
    have t := (aux_sym_7983 (𝔲 := b.𝔲) a x₀ aux_sym_8424 i d).1 p hp
    exact ⟨t.1, (aux_eq_lem_825 aux_sym_8424 l1 b.𝒟.symm i d hp).2.2, ((aux_sym_2832.aux_lem_4573 a.G a.l i (aux_sym_2832.aux_lem_30314 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      aux_lem_13846 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (aux_lem_6031 a b.𝒟.symm i) (aux_lem_28735 x₀ aux_sym_3763 d)⟩
  have aux_sym_3836 : ∀ (b : aux_sym_6119 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (aux_sym_9078.ex (1 / (2 * M ^ 2))) = aux_sym_9078.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      AuxNs39 (b.B.X b.r) (b.θ S) σ p p₁ → aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p₁.1) p₁.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ aux_sym_7014 aux_sym_619 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := aux_lem_12394 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [aux_sym_2838, map_mul] at h; exact h) (b.𝒟.aux_sym_82 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.fld_2746 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ aux_sym_7014).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := aux_sym_2832.AuxNs462.finrank_eq_lem_9 a.l (D := b.𝒟) (am _ _ _) h1.1
    have aux_sym_7858 := aux_sym_2832.AuxNs462.finrank_eq_lem_9 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, aux_sym_9368⟩ := (S.C b.B.D).ex M σ M0 h3 aux_sym_619
    obtain ⟨y, w, m1, aux_sym_1112⟩ := x1 _ h1.2
    obtain ⟨-, aux_sym_2778, s, s0, y2⟩ := aux_sym_9368 _ _ _ m1 aux_sym_1112
    obtain ⟨s', h_step_51066, h_step_28263⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y aux_sym_2778 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_step_51066 (inv_ne_zero s0), by
      rw [y2, h_step_28263, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨aux_sym_7858.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, aux_lem_13846 x₀ (((x₀.lv _ M).1 δ).1 d).1 aux_sym_2778, (aux_sym_4629 S _ σ _ _ _ m1).1]⟩
  let G := fun (j : aux_sym_6957 b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, aux_sym_2832.aux_sym_7570 j.𝔮 x.1 ∧ aux_sym_9112 j.l j.h_step_15204 j.t x x' ∧ AuxStruct77 b.𝔲 j.n j.l x
  have aux_sym_6196 : ∀ c n l, R ≤ c → aux_sym_1601 l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, AuxStruct77 b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩
    obtain ⟨𝔟, 𝔮, h_step_15204, aux_sym_2540, aux_sym_993, t, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_5498 g M (lv.mono (by norm_num) le_rfl) b fb c (aux_lem_9220 aux_sym_8806 lc) E' E₂ e' h e₂ h₂
      (aux_lem_30134 aux_sym_4639 lc) (aux_lem_30134 h_step_43428 lc) l x g1 g2 sz
    have nb : aux_sym_2832.aux_sym_5787 𝔟 x.1 := (((a.l.fld_1691 g b.r).2.2 _ aux_sym_1323.1).2.2.2.1 𝔟 fun A h => aux_sym_1323.2.1 A (aux_sym_4065.sl.le.1 h)).2 ((aux_sym_1323.aux_le_lem_7911 a.l).trans aux_sym_4065.sl.le.2.1)
    have aux_sym_1573 : AuxStruct77 b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, aux_sym_1492, aux_sym_4257.le.trans aux_sym_8244, aux_sym_10718, by
      rw [← aux_sym_1654, le_antisymm ((aux_sym_2832.aux_le_lem_9442 a.l g1.1 nb aux_sym_4257.ge).trans (aux_sym_2832.aux_le_lem_2017 inf_le_right _))
        ((aux_sym_2832.aux_le_lem_9442 a.l nb g1.1 aux_sym_4257.le).trans (aux_sym_2832.aux_le_lem_2017 inf_le_right _))]⟩
    let j : aux_sym_6957 b h e₂ R := ⟨_, n, _, 𝔮, h_step_15204, aux_sym_2540, aux_sym_993, t, x, lc.trans (lF c), aux_sym_9620, aux_sym_4065, aux_sym_1573, aux_sym_1323⟩
    obtain ⟨x', w⟩ := (s2 j x aux_sym_1573.1 aux_sym_1323).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', aux_mem_lem_2483 rfl, aux_sym_1323, w, aux_sym_1573⟩
  have aux_sym_6713 : ∀ p ∈ b.B.X b.r, AuxStruct77 b.𝔲 (finrank ℚ b.𝔲) (aux_sym_2832.aux_decl_215 g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_eq_lem_40 n.2
    have z : finrank ℝ ↥(aux_sym_4713 (⊥ : aux_sym_5898 b.B.E.n) ⊓ b.B.E.pp (b.B.aux_decl_311 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_eq_lem_83.trans (finrank_bot _ _)).le
    have m := (((a.l.fld_1691 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, aux_sym_2832.aux_subset_lem_45 le_sup_right _, aux_subset_lem_219 bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (aux_sym_3505 j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → aux_sym_5591 (b.θ S p) (b.θ S q) →
      aux_sym_5591 ((j.aux_sym_9982 h).θ S p') ((j.aux_sym_9982 h).θ S q') → (aux_sym_3505 j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', h_step_51066, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (aux_sym_3505 j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((aux_sym_3505 j).mem _ _ r).1 p' ((aux_sym_3505 j).mem _ _ r).2.1 s s' s0 h_step_51066).2 r P u)
  have aux_sym_6979 : ∀ (b : aux_sym_6119 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, aux_sym_5591 (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((aux_sym_1403 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (aux_subset_lem_64 (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, aux_sym_5591 x y → aux_sym_5591 x z → aux_sym_5591 y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', h_step_51066, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero h_step_51066 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have aux_sym_1009 : ∀ j, aux_sym_3464 (aux_sym_3505 j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, aux_sym_9222, aux_sym_8248⟩ := j.sc.two
    have := aux_sym_5032 g M lv b fb j.c (aux_lem_9220 aux_sym_8806 j.le) _ j.aux_sym_993 (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (aux_lem_30134 h_step_43428 j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (aux_sym_9222 Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (aux_sym_9858 j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (aux_sym_8248 x x').2 q, ptr (aux_sym_6979 b p hp x u) c1, ptr (aux_sym_6979 (j.aux_sym_9982 h) p' hp' x' u') c2⟩
    have k' := (aux_sym_8248 z z').1 k
    exact ⟨z, z', (aux_sym_9858 j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, aux_mem_lem_2483 rfl, z', aux_mem_lem_2483 rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ aux_sym_8270 Φ y := fun u => u.trans (aux_le_lem_8743 (m := 5) (n := 99) aux_sym_8744 (by norm_num) _)
  refine ⟨aux_sym_6957 b h e₂ R, fun j => (f (j.aux_sym_9982 h)).aux_sym_251, aux_sym_3505, G, aux_sym_6957.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), aux_sym_1009 j,
    fun R' l => aux_lem_18548 a.h0 (aux_sym_4329 g M (lv.mono (by norm_num) le_rfl) _ _ R' (aux_lem_9220 (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := aux_sym_6196 R _ (aux_sym_2832.aux_decl_215 g b.𝔲, ⊥) le_rfl ⟨aux_sym_2832.aux_sym_3964.aux_lem_28905 a.l g aux_sym_8806.1.2.2.2, 1, le_trans (by norm_num) aux_sym_7269, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (aux_mem_lem_2483 rfl) (aux_sym_6713 p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.aux_sym_1573.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := aux_sym_3620.E 1 R) ?_ ((aux_le_lem_461 (m := 0) aux_sym_8744 aux_sym_7269 le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact aux_sym_3620.aux_sym_10407 aux_sym_7269 (aux_sym_3620.Le.mono (j := 2) (aux_sym_3620.Le.add (aux_sym_3620.Le.mul (aux_sym_3620.Le.aux_decl_256 aux_sym_8806.1.1.2) (aux_sym_3620.Le.aux_decl_256 aux_sym_8806.1.1.2)) (aux_sym_3620.Le.aux_decl_256 aux_sym_8806.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, aux_sym_6438⟩ => ⟨𝔫, a1, a2, a3, aux_sym_2832.aux_lem_21235 aux_sym_6438 l'⟩)
      fun ⟨U, Y, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨U, Y, a1, a2, a3, aux_sym_6438, aux_sym_6135.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, aux_sym_8244, aux_sym_10718, -⟩
    refine ⟨(aux_sym_9858 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨aux_sym_3129, aux_sym_2778, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ aux_sym_2778 (inv (j.aux_sym_9982 h) p' hp' x' v).2.1 (h_step_36735 (j.aux_sym_9982 h) _ p' hp') (h_step_36735 b fb p hp)
      (aux_sym_6281 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x aux_sym_3129)).1).2.2.2.1 fun z q => ⟨aux_sym_8244 q.1, aux_sym_10718 q.2⟩) (s2 j x g1 q).1 (aux_sym_7098 j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ c1 c2
    have aux_sym_10777 := le_refl (Φ j.c)
    have h_step_38197 : σ (aux_sym_9078.ex (1 / (2 * M ^ 2))) = aux_sym_9078.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (aux_lem_27089 (aux_lem_7498 (n := 2 * M ^ 2) (by positivity)) (((aux_sym_3620.aux_sym_10407 aux_sym_7269 (aux_sym_3620.Le.mono (j := 3) (aux_sym_3620.Le.mul aux_sym_3620.Le.aux_sym_373
        (aux_sym_3620.Le.pow (aux_sym_3620.Le.aux_decl_256 aux_sym_2561) aux_sym_3620.Le.aux_sym_373)))).trans (aux_le_lem_461 (m := 0) aux_sym_8744 aux_sym_7269 le_rfl)).trans (aux_sym_8744.mono j.le)))
      exact_mod_cast this
    have h_step_43116 := hσ _ (aux_lem_27089 (aux_sym_3843.nm.nm _ M R aux_sym_8806.2.1 ⟨M0, h3, aux_sym_2561⟩).ζ (aux_sym_8744.mono j.le))
    have h_step_36088 := hσ _ (aux_lem_27089 (aux_sym_3843.nm.nm _ M R aux_sym_8806.2.2.2.1 ⟨M0, h3, aux_sym_2561⟩).ζ (aux_sym_8744.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (aux_sym_9858 j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := aux_sym_1009 j () (b.θ S p, (j.aux_sym_9982 h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.aux_sym_9982 h).θ S p') (fun P Q u1 aux_sym_8753 => by
        have ev : ∀ P, aux_sym_4729.AuxNs30 (Φ j.c) P → aux_sym_4729.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.aux_sym_9982 h).θ S p') P = σ (aux_sym_4729.ev (b.θ S p, (j.aux_sym_9982 h).θ S p') P) :=
          fun P u => by
            rw [aux_sym_4729.ev, aux_sym_4729.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q aux_sym_8753)).symm) ⟨p, p', (aux_sym_9858 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have aux_sym_8801 : ∀ {κ : Type} (x : κ → ℂ), aux_sym_5591 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (aux_sym_8801 _)) c1.2.2) (ptr (ptr d2 (aux_sym_8801 _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨aux_sym_3389, -, aux_sym_8407, aux_sym_6691, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 x'.1) x'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 p'.1) p'.1, -, aux_sym_6438 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.aux_sym_9982 h) p' hp' x' v
    obtain ⟨-, -, aux_sym_5404 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 y'.1) y'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 p₁'.1) p₁'.1, -, aux_sym_9087 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.aux_sym_9982 h) p₁' c2.2.1 y' v'
    have d1 := (aux_sym_3836 b σ _ _ h_step_38197 h_step_43116 c1).1
    obtain ⟨d2 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 p₁'.1) p₁'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 j.aux_sym_2540 p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      aux_sym_3836 (j.aux_sym_9982 h) σ _ _ h_step_38197 h_step_36088 c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (aux_lem_27089 u ((aux_sym_8744.mono j.le).trans aux_sym_10777))) _ _ c1
    have aux_sym_5663 := (aux_sym_4629 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨aux_sym_7858, aux_sym_755, -⟩ := a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have aux_sym_6595 := q.aux_eq_lem_13396 a.l q'
    have aux_sym_8197 := w.2.2.1.aux_eq_lem_13396 a.l w'.2.2.1
    have h_step_33036 : _ ≤ aux_sym_2832.aux_sym_5355 (_ ⊓ aux_sym_2832.aux_sym_2974 b.𝔲 x.1) x.1 := aux_sym_2832.aux_le_lem_9442 a.l g1.1 ((ad b x a0).1.aux_sym_9307 a.l) aux_sym_8244
    have f1 := (aux_sym_6281 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (aux_sym_6281 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have aux_sym_2616 := aux_le_lem_10471 x₀ g1.2 (aux_lem_4423 (aux_lem_32166 g1.2.1)) aux_sym_10718
    have aux_sym_9157 := aux_le_lem_1167 g1.2 w'.1.2.1
    have aux_sym_3991 := aux_le_lem_1167 w'.1.2 g1.2.1
    exact ⟨((a.l.fld_256 g b.r _ _ w'.1.1).2.2.2.1 (aux_sym_2832.aux_sym_2974 b.𝔲 y.1) ((ad b y aux_sym_3389).1.aux_sym_9307 a.l)).2.2.2.1.2 (by omega),
      aux_lem_11270 x₀ w'.1.2 (aux_lem_4423 (aux_lem_32166 w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ id
    have aux_sym_7980 : j.c ≤ c := (lF _).trans zc
    have aux_sym_491 := j.le.trans aux_sym_7980
    obtain ⟨n1, aux_sym_6544⟩ := j.sc.sz
    obtain ⟨n, l, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ n l, j.n < n ∧ AuxStruct77 b.𝔲 n l x ∧ aux_sym_1601 l (Φ c) := by
      rcases (inv (j.aux_sym_9982 h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_sym_1564 g b.r c (aux_sym_7269.trans aux_sym_491) (aux_sym_8806.1.1.2.trans aux_sym_491) _ _ _ _ _ _ _ b.𝒟.symm j.aux_sym_993.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 aux_sym_8244 (aux_sym_2832.aux_lem_21235 n1 aux_sym_7980) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, aux_sym_1112, aux_sym_9946, aux_sym_10718, rfl⟩, aux_sym_8362, aux_sym_6544.imp fun _ q => ⟨(q.1.trans aux_sym_7980).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_le_lem_8715 x₀ y₀.aux_sym_9828 (aux_sym_9830 _ c (aux_lem_30134 aux_sym_8806.2.2.2.1 aux_sym_491)) g1.2 aux_sym_10718 w.2.2.2.1 w.2.2.2.2
          (aux_sym_6544.imp fun _ q => ⟨q.1.trans aux_sym_7980, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, aux_sym_8244, aux_sym_1112, rfl⟩, aux_sym_2832.aux_lem_21235 n1 (aux_sym_7980.trans (lF _)), aux_sym_3185⟩
    obtain ⟨j', p'', e1, e2, k⟩ := aux_sym_6196 _ n l (aux_sym_491.trans (lF c)) aux_sym_3657 p hp x u aux_sym_5555
    exact ⟨j', p'', aux_sym_5336.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end AuxNs5875
