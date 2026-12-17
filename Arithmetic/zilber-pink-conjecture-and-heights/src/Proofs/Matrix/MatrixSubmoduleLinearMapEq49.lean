import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Complex.ComplexLe4
import Proofs.Polynomial.PolyMatrixSubmoduleIff6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff5
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs1666
open aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.L AuxNs1671.AuxNs6218 Matrix
open aux_sym_6671.aux_sym_2902.aux_sym_6279 (aux_sym_5035 linearMapDef_122 aux_sym_352 aux_eq_lem_1239 aux_iff_lem_81 aux_sym_1815 aux_eq_lem_7112 aux_eq_lem_15698 aux_iff_lem_1557)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (mono aux_sym_294)
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_2788)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E aux_sym_9779 E' E₂ : AuxStruct54} {e' : Fin aux_sym_9779.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : aux_sym_5898 E.n} {t : aux_sym_3583 E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem aux_sym_5630 (U V : aux_sym_5898 E.n) : aux_sym_2902.aux_sym_6519 E U V = aux_sym_2804 E U V := Submodule.ext fun a => by
  simp only [aux_sym_2902.aux_sym_6519, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [aux_eq_lem_10312, neg_mem_iff]
theorem aux_sym_299 (h : aux_sym_2902.auxDef_688 e') (q : aux_sym_2902.auxDef_688 e₂) (s : E.Sub U) {W : aux_sym_5898 E.n} (s' : E.Sub W) (l : W ≤ aux_sym_2804 E U U) {X : ℕ} (o : 1 ≤ X) (h1 : aux_sym_2902.AuxNs4273 U X)
    (h2 : aux_sym_2902.AuxNs4273 W X) : ∃ G, E₂.Sub G ∧ aux_sym_2902.AuxNs4273 G X ∧ ∀ a c b, aux_sym_5035 e₂ a (aux_sym_5035 e' c b) ∈ aux_sym_4713 G ↔ b ∈ aux_sym_4713 W ∧ a - b ∈ aux_sym_4713 U := by
  let G := aux_sym_6869 ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, aux_sym_5035 e₂ a (aux_sym_5035 e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (aux_sym_2902.aux_sym_297 e₂ a (aux_sym_2902.aux_sym_297 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      aux_sym_2902.aux_sym_297 e₂ a (aux_sym_2902.aux_sym_297 e' c b) ∘ (e₂ ∘ .inl) - (aux_sym_2902.aux_sym_297 e₂ a (aux_sym_2902.aux_sym_297 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [aux_sym_6641, aux_sym_4129, aux_sym_4129]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (aux_sym_1815 e₂ a) (aux_sym_1815 e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (aux_sym_1815 e' a') (aux_sym_1815 e' b')
    rw [m] at u v
    rw [aux_sym_2902.aux_sym_6279.aux_eq_lem_15649 q, aux_sym_2902.aux_sym_6279.aux_eq_lem_15649 h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [aux_eq_lem_10312 b']
    simp only [aux_sym_6328, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 e₂ z
    obtain ⟨c, b, rfl⟩ := aux_sym_1815 e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}).comap (linearMapDef_122 ℚ e₂ ∘ₗ LinearMap.id.prodMap (linearMapDef_122 ℚ e'))
    have k : ∀ (a : aux_sym_3583 E.n ℤ) (c : aux_sym_3583 aux_sym_9779.n ℤ) (b : aux_sym_3583 E.n ℤ), aux_sym_7755 b ∈ W → aux_sym_7755 a - aux_sym_7755 b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (aux_sym_7755 a, aux_sym_7755 c, aux_sym_7755 b) ∈ V :=
      fun a c b aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 => Submodule.subset_span ⟨(m _ _ _).2 ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_5035 e₂ a (aux_sym_5035 e' c b), by rw [aux_eq_lem_15698, aux_eq_lem_15698]; rfl,
        N.aux_lem_18046 (P := (|·| ≤ (X : ℤ))) aux_sym_3657 (N.aux_lem_18046 (P := (|·| ≤ (X : ℤ))) aux_sym_9236 aux_sym_4183)⟩
    have z0 : ∀ n, aux_sym_7755 (0 : aux_sym_3583 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have aux_sym_5336 : (a - b, 0, 0) ∈ V := aux_sym_294 (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have aux_sym_5555 : (b, 0, b) ∈ V := aux_sym_294 (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have aux_sym_3657 : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show aux_sym_7755 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [aux_sym_7755, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem aux_sym_5336 aux_sym_5555) aux_sym_3657
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [aux_lem_33201, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ aux_sym_5035 e₂ a (aux_sym_5035 e' c b) = aux_sym_5035 e₂ (φ ∘ a) (φ ∘ aux_sym_5035 e' c b) from aux_lem_28665 φ, show φ ∘ aux_sym_5035 e' c b = aux_sym_5035 e' (φ ∘ c) (φ ∘ b) from aux_lem_28665 φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def aux_sym_1065 (U : aux_sym_5898 E.n) (t : aux_sym_3583 E.n ℤ) (a b : aux_sym_3583 E.n ℝ) : Prop := E.aux_sym_5787 U a ∧ b ∈ E.aux_sym_179 U a ∧ aux_sym_2902.AuxNs2409 E U t b
theorem aux_sym_5436 {n : ℕ} (γ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
theorem aux_lem_30134 (s : aux_sym_2788 E R) {R' : ℕ} (l : R ≤ R') : aux_sym_2788 E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem aux_sym_212 (g : AuxStruct114 F) (_ : aux_sym_6058 R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (aux_le_lem_6523 l _)).trans (g.le _)).trans (aux_le_lem_9924 g le_rfl)
theorem aux_sym_8008 (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (g : AuxStruct114 F) (s : aux_sym_2788 E R) {j : ℕ} (l : 4 ≤ j) {U : aux_sym_5898 E.n} (h : aux_sym_2902.AuxNs4273 U (F^[j] R)) :
    (∀ y, E.aux_sym_5787 U y → ∃ N ≤ F^[j + 1] R, E.AuxNs313 U N) ∧ ∀ V, aux_sym_2902.AuxNs4273 V (F^[j] R) → aux_sym_2902.AuxNs4273 (U ⊓ V) (F^[j + 1] R) ∧ aux_sym_2902.AuxNs4273 (aux_sym_2804 E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := aux_sym_10448 E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : aux_sym_6058 (F^[j] R) := le_trans s.1 (aux_le_lem_8743 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := aux_sym_212 g s.1 (aux_sym_4729.AuxNs4961.aux_sym_9569 b (aux_sym_4729.AuxNs4961.ad (j := 0) b le_rfl (aux_sym_4729.AuxNs4961.aux_sym_2745 b (by decide)))
    (aux_sym_4729.AuxNs4961.aux_sym_151 (((c1.trans (aux_le_lem_6523 (by decide) R)).trans (aux_le_lem_3118 g 4 R)).trans (aux_le_lem_8743 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, aux_sym_5630 U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : AuxStruct44)
include x
theorem aux_sym_1065.aux_sym_192 {γ : aux_sym_5527 E.n} (g : γ ∈ E.aux_sym_5807 3) {a b} (h : aux_sym_1065 U t a b) : aux_sym_1065 (U.map (aux_sym_5088 γ).mulVecLin) (γ.1 *ᵥ t) (aux_sym_47 γ a) (aux_sym_47 γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 g h.1).1, (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 g h.1).2.1.le ⟨b, h.2.1, rfl⟩, aux_sym_2902.aux_sym_463.aux_lem_30875 g h.2.2⟩
theorem aux_lem_6229 {γ : aux_sym_5527 E.n} (g : γ ∈ E.aux_sym_5807 3) {a} (h : E.aux_sym_7570 U a) : E.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ a) :=
  have n := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 (((x.lv E 3).1 γ).1 g).1 (aux_lem_4423 h)).1
  ⟨n.1, n.2.1, aux_sym_122.aux_mem_lem_127 h.2.2⟩
theorem aux_sym_27 (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (g : AuxStruct114 F) (h : aux_sym_2902.auxDef_688 e') (q : aux_sym_2902.auxDef_688 e₂) (s : aux_sym_2788 E R) (u : E.Sub U) (m : aux_sym_7755 t ∈ U) (h1 : aux_sym_2902.AuxNs4273 U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, aux_sym_2902.AuxNs4273 G (F^[8] R) ∧ ∀ a c b, E₂.aux_sym_7570 G (aux_sym_5035 e₂ a (aux_sym_5035 e' c b)) ↔ c ∈ aux_sym_9779.X ∧ aux_sym_1065 U t a b := by
  have aux_sym_3389 : ∀ X, aux_sym_2902.AuxNs4273 (⊥ : aux_sym_5898 E.n) X := fun _ => show (⊥ : aux_sym_5898 E.n) ≤ _ from bot_le
  have s1 := ((aux_sym_8008 aux_sym_10448 g s le_rfl (U := Submodule.span ℚ {aux_sym_7755 t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (aux_sym_3389 _)).2
  have s2 := ((aux_sym_8008 aux_sym_10448 g s (j := 5) (by decide) (mono h1 (aux_le_lem_8743 g (by decide) R))).2 _ s1).1
  have aux_sym_7098 := ((aux_sym_8008 aux_sym_10448 g s (j := 6) (by decide) s2).2 _ (aux_sym_3389 _)).2
  have aux_sym_9858 := ((aux_sym_8008 aux_sym_10448 g s (j := 7) (by decide) (mono ((aux_sym_8008 aux_sym_10448 g s le_rfl h1).2 _ h1).2 (aux_le_lem_8743 g (by decide) R))).2 _ aux_sym_7098).1
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_sym_299 h q u (W := _ ⊓ _) (fun a p b r => ⟨aux_lem_20483 le_rfl a p.1 b r.1, aux_lem_20483 bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (aux_le_lem_8743 g (Nat.zero_le 8) R))) (mono h1 (aux_le_lem_8743 g (by decide) R)) aux_sym_9858
  have hC : ∀ a, a ∈ U ⊓ aux_sym_2804 E (Submodule.span ℚ {aux_sym_7755 t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ aux_sym_7755 t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := aux_sym_8244 a c b
  rw [aux_eq_lem_7561, Submodule.mem_inf, aux_iff_lem_868, aux_iff_lem_868, aux_lem_2528] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ => ⟨(aux_iff_lem_1557 q _ _).2 ⟨p2.1, (aux_iff_lem_1557 h _ _).2 ⟨p1, aux_sym_838.1⟩⟩, g1, this.2
    ⟨⟨((x.aux_sym_5791 E U a p2).1 b aux_sym_838).1.2.2, fun a v => aux_sym_2364.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem aux_sym_838.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (aux_iff_lem_1557 q _ _).1 p1
  obtain ⟨r2, aux_sym_1252⟩ := (aux_iff_lem_1557 h _ _).1 r2
  obtain ⟨⟨aux_sym_8663, aux_sym_1726⟩, aux_sym_9842⟩ := this.1 p2
  exact ⟨r2, ((x.aux_sym_5791 E U b ⟨aux_sym_1252, u, aux_sym_8663⟩).1 a ⟨r1, aux_sym_9842⟩).1, ⟨aux_sym_1252, by simpa using neg_mem aux_sym_9842⟩, m, fun a v w => aux_sym_1726 a ((hC a).2 ⟨v, w⟩)⟩
theorem aux_lem_276 (t1 : aux_sym_2902.AuxNs475) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (g : AuxStruct114 F) (re : aux_sym_4729.auxDef_12687 F) (pt : aux_sym_4729.AuxNs5415.auxDef_6750 F) (h : aux_sym_2902.auxDef_688 e') (q : aux_sym_2902.auxDef_688 e₂) (s : aux_sym_2788 E R)
    (s₂ : aux_sym_2788 E₂ R) {y c₀} (n : E.aux_sym_5787 U y) (c0 : c₀ ∈ aux_sym_9779.X) {N : ℕ} (l : N ≤ R) (d : E.AuxNs313 U N) : ∃ t G, (∀ y, E.aux_sym_5787 U y → ∃ y', aux_sym_1065 U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.AuxNs313 G n) ∧ ∀ a c b, E₂.aux_sym_7570 G (aux_sym_5035 e₂ a (aux_sym_5035 e' c b)) ↔ c ∈ aux_sym_9779.X ∧ aux_sym_1065 U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have aux_sym_1524 := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 aux_sym_1524 n).1
  obtain ⟨v, aux_sym_6589⟩ := ((x.aux_sym_10256 E _ _ n').2.1 N).1 (aux_sym_122.aux_lem_17073 aux_sym_1524 d)
  obtain ⟨t₀, t2, aux_sym_9222⟩ := pt E R _ s le_rfl
  have b : ∀ j, aux_sym_6058 (F^[j] R) := fun j => le_trans s.1 (aux_le_lem_8743 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := aux_sym_212 g s.1 (j := 2) (aux_sym_4729.AuxNs4961.aux_sym_255 (b 2) (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl) (aux_sym_4729.AuxNs4961.aux_sym_9569 (j := 0) (b 2)
    (l.trans (aux_le_lem_8743 g (Nat.zero_le 2) R)) (aux_sym_4729.AuxNs4961.aux_sym_2745 (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (aux_lem_30134 s (aux_lt_lem_777 g R).le)).2.1 _ _ N v r n' aux_sym_6589 i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := aux_sym_212 g s.1 (j := 3) (aux_sym_4729.AuxNs4961.aux_sym_255 (b 3) (aux_sym_4729.AuxNs4961.aux_sym_151 (s.2.1.1.trans (aux_le_lem_8743 g (Nat.zero_le 3) R)))
    (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) (b 3) le_rfl (aux_le_lem_8743 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := aux_sym_27 x aux_sym_10448 g h q s n'.2.1 (aux_sym_6589.2 t₀).1 (aux_sym_2902.aux_sym_463.aux_sym_5684 aux_sym_6589 n' fun i => Submodule.subset_span ⟨(aux_sym_6589.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (aux_le_lem_8743 g (by decide) R))⟩) fun i => (aux_sym_2902.aux_sym_5562.aux_sym_2926 (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (aux_iff_lem_81 q x.lv dvd_rfl _).2 ⟨_, hγ, _, (aux_iff_lem_81 h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, aux_sym_47 (aux_sym_352 e₂ γ (aux_sym_352 e' 1 γ)) (aux_sym_5035 e₂ a (aux_sym_5035 e' c b)) = aux_sym_5035 e₂ (aux_sym_47 γ a) (aux_sym_5035 e' c (aux_sym_47 γ b)) := fun a c b => by
    rw [aux_eq_lem_1239, aux_eq_lem_1239, aux_sym_122.aux_sym_324]
  have aux_sym_6869 : ∀ a b, aux_sym_1065 _ (v *ᵥ t₀) (aux_sym_47 γ a) b → aux_sym_1065 U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (aux_sym_47 γ⁻¹ b) := fun a b w => by
    have := aux_sym_1065.aux_sym_192 x (U := U.map (aux_sym_5088 γ).mulVecLin) (inv_mem hγ) w
    rwa [aux_eq_lem_259, aux_sym_5436] at this
  have ex : ∀ y, E.aux_sym_5787 U y → ∃ y', aux_sym_1065 _ (v *ᵥ t₀) (aux_sym_47 γ y) y' := fun y n =>
    have n' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 aux_sym_1524 n).1
    (t1 E t₀ _ _ N v aux_sym_9222 n' aux_sym_6589).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (aux_sym_8008 aux_sym_10448 g s₂ (by decide) g1).1 _ (aux_lem_4423 ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, aux_sym_6869 y y' w⟩, ⟨N', d1, aux_sym_122.aux_lem_17073 (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := aux_lem_6229 x (inv_mem (inv_mem p)) w
    rw [aux_eq_lem_259, inv_inv, e1, g2] at this
    exact ⟨this.1, aux_sym_5436 γ b ▸ aux_sym_6869 a _ this.2⟩
  · have := aux_sym_1065.aux_sym_192 x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := aux_lem_6229 x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, aux_sym_5436] at this

theorem aux_sym_5498 (a : AuxStruct182) (t1 : aux_sym_2902.AuxNs475) (sl : AuxNs893.auxDef_2530) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (S : aux_sym_10109) (g : AuxStruct114 F) (re : aux_sym_4729.auxDef_12687 F) (pt : aux_sym_4729.AuxNs5415.auxDef_6750 F) :
    auxDef_11797 (aux_sym_8270 F) S := by
  intro g₀ M lv b _ R aux_sym_8806 E' E₂ e' h e₂ q _ s₂ l z n u ⟨aux_sym_7014, N, aux_sym_619, aux_sym_2634⟩
  obtain ⟨𝔮, 𝔟, h_step_15204, aux_sym_2540, 𝒟, γ, a1, a2, a3, s, aux_sym_4494, hγ, hs⟩ := sl g₀ M lv b.r R aux_sym_8806.1.1 b.𝔲 l.1 z.1 n.1 u aux_sym_7014
  obtain ⟨t, G, p1, ⟨N', p2, aux_sym_838⟩, aux_sym_2364⟩ := aux_lem_276 x t1 aux_sym_10448 g re pt h q aux_sym_8806.2.2.2.1 s₂ n.2 ((b.B.aux_sym_10405.2.1 _ _).1 n.2.1).1 aux_sym_619 aux_sym_2634
  obtain ⟨𝔥, h_step_42081, h_step_39911⟩ := aux_sym_2832.AuxNs5361.aux_iff_lem_911 a.l.aux_sym_8447 𝔮 𝔟 h_step_15204 a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_step_15204 (.inr (.inr rfl))
  have e1 : aux_sym_3620.E 20 R ≤ F^[1] R := aux_le_lem_461 g (m := 0) s₂.1 le_rfl
  have aux_sym_8407 : aux_sym_6058 (F^[1] R) := le_trans s₂.1 (aux_lt_lem_777 g R).le
  have e2 := aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) aux_sym_8407 e1 e1
  have aux_sym_7858 := (aux_sym_212 g s₂.1 (aux_sym_4729.AuxNs4961.ad aux_sym_8407 e2 e2)).trans (aux_le_lem_8743 g (n := 99) (by decide) R)
  replace e1 := e1.trans (aux_le_lem_8743 g (n := 99) (by decide) R)
  have nb : ∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_2832.aux_sym_5787 𝔟 T := fun T k =>
    (((a.l.fld_1691 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.aux_le_lem_7911 a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, h_step_15204, aux_sym_2540, 𝒟, t, a1, a2, a3, ⟨⟨aux_sym_4494.1.1.trans e1, aux_sym_4494.1.2.trans e1⟩, aux_sym_4494.2.1.trans e1, fun i => (aux_sym_4494.2.2.1 i).trans e1,
    le_trans aux_sym_4494.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨aux_sym_2832.aux_lem_21235 ⟨γ, hγ, aux_sym_2832.AuxNs5361.aux_lem_31897 c1 s1⟩ e1, N, aux_sym_619.trans (aux_le_lem_8743 g (Nat.zero_le 99) R), aux_sym_2634⟩, 𝔥, G,
    aux_sym_2832.AuxNs5361.of_submodule_lem_26 a.l hγ a1.2.1 s.le.1 s.le.2.2.1 h_step_42081 e1 aux_sym_7858 (aux_sym_2832.AuxNs5361.aux_lem_31897 c1 s1) (aux_sym_2832.AuxNs5361.aux_lem_31897 c2 s2),
    ⟨N', p2.trans (aux_le_lem_8743 g (by decide) R), aux_sym_838⟩, h_step_39911, fun w w' => ⟨fun ⟨aux_sym_5336, aux_sym_5555⟩ => ?_, fun ⟨k, r⟩ => ⟨(h_step_39911 _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (aux_sym_2364 _ _ _).2 ⟨((h.2.1 _ _).1 (aux_lem_4089 (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := (h_step_39911 _).1 aux_sym_5336
  obtain ⟨rfl, rfl⟩ := aux_eq_lem_14366 e
  obtain ⟨-, aux_sym_7150, aux_sym_9378⟩ := (aux_sym_2364 _ _ _).1 aux_sym_5555
  exact ⟨aux_sym_3657, ⟨nb _ aux_sym_3657, aux_sym_7150⟩, aux_sym_4183, aux_sym_9236, aux_sym_9378⟩
end AuxNs5875.AuxNs1666
