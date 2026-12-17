import Proofs.MvPolynomial.MvpolyMatrixSubmodule79
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff4
import Proofs.Polynomial.PolyMatrixTraceEq3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 Matrix Polynomial
open aux_sym_6671.aux_sym_2902.aux_sym_6279 (aux_sym_5035 linearMapDef_122 aux_sym_352 aux_eq_lem_1239 aux_iff_lem_81 aux_sym_1815 aux_iff_lem_1301 aux_eq_lem_7112 aux_eq_lem_15698 aux_iff_lem_1557)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (aux_decl_11 mono aux_sym_294)
open aux_sym_2832 (aux_sym_2836 aux_decl_215 AuxNs3229)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : AuxStruct54} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : aux_sym_2902.auxDef_688 e)
include q
theorem aux_iff_lem_287 {U : aux_sym_5898 E.n} (s : E.Sub U) {X : ℕ} (h : aux_sym_2902.AuxNs4273 U X) (h' : aux_sym_2902.AuxNs4273 (aux_sym_2902.aux_sym_6519 E U U) X) : ∃ G, E₂.Sub G ∧ aux_sym_2902.AuxNs4273 G X ∧
    ∀ a b, aux_sym_5035 e a b ∈ aux_sym_4713 G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U) ∧ a - b ∈ aux_sym_4713 U := by
  let G := aux_sym_6869 (e ∘ .inr) (aux_sym_2804 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, aux_sym_5035 e a b ∈ G ↔ b ∈ aux_sym_2804 E U U ∧ a - b ∈ U := fun a b => by
    show aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inr) ∈ aux_sym_2804 E U U ∧ aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inl) - aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [aux_sym_6641, aux_sym_4129]
  have t : aux_sym_2902.aux_sym_6519 E U U = aux_sym_2804 E U U := Submodule.ext fun a => by
    simp only [aux_sym_2902.aux_sym_6519, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [aux_eq_lem_10312, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (aux_sym_1815 e a) (aux_sym_1815 e b)
    rw [m] at u v
    rw [aux_sym_2902.aux_sym_6279.aux_eq_lem_15649 q, m]
    refine ⟨aux_lem_20483 le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [aux_eq_lem_10312 b']
    simp only [aux_sym_6328, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 e z
    rw [m] at u
    rw [show aux_sym_5035 e a b = aux_sym_5035 e (a - b) 0 + aux_sym_5035 e b b by rw [aux_eq_lem_7112, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (aux_sym_294 (W := W.comap (linearMapDef_122 ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, aux_sym_5035 e c 0, by rw [aux_eq_lem_15698]; rfl, N.aux_lem_18046 (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (aux_sym_294 (W := W.comap (linearMapDef_122 ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, aux_sym_5035 e c c, by rw [aux_eq_lem_15698]; rfl, N.aux_lem_18046 (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← aux_iff_lem_868]
    simp only [aux_lem_33201, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ aux_sym_5035 e a b = aux_sym_5035 e (φ ∘ a) (φ ∘ b) from aux_lem_28665 φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem aux_le_lem_9346 (x : AuxStruct44) (aux_sym_10448 : aux_sym_2902.aux_sym_5618) : ∃ c : ℕ, ∀ (N : ℕ) y y', aux_sym_2733 E N y y' → ∃ G, E₂.aux_sym_7570 G (aux_sym_5035 e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.AuxNs313 G N') ∧
    ∀ w, E₂.aux_sym_7570 G (aux_sym_5035 e y' w) → w ∈ E.aux_sym_179 (E.aux_decl_364 y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (aux_sym_10448 E) (aux_sym_10448 E₂)
  choose C1 h1 using fun P : aux_sym_5527 E.n => aux_sym_2902.aux_sym_463.aux_sym_1650 x.aux_sym_1650 P hc
  obtain ⟨k, hk⟩ := aux_decl_11 (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (aux_sym_122.aux_lem_17073 g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_iff_lem_287 q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.aux_sym_7570 G (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ y)) := ⟨(aux_iff_lem_1557 q _ _).2 ⟨m'.1, o'.1⟩, g1, (aux_sym_8244 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, aux_sym_9054⟩ := (hb _ _ g2).1 _ (aux_lem_4423 ad)
  have p := (((x.lv E₂ 3).1 _).1 ((aux_iff_lem_81 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : aux_sym_47 (aux_sym_352 e (η * γ⁻¹) γ⁻¹) (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ y)) = aux_sym_5035 e (aux_sym_47 η v) y := by
    rw [aux_eq_lem_1239, ← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel_right, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have aux_sym_6544 := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 p (aux_lem_4423 ad)).1
  refine ⟨_, e1 ▸ ⟨aux_sym_6544.1, aux_sym_6544.2.1, aux_sym_122.aux_mem_lem_127 ad.2.2⟩, ⟨N', nb.trans (hk _), aux_sym_122.aux_lem_17073 p aux_sym_9054⟩, fun w u => ?_⟩
  have u1 := aux_sym_122.aux_mem_lem_127 (γ := (aux_sym_352 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : aux_sym_5035 e (aux_sym_47 η v) w = aux_sym_47 (aux_sym_352 e (η * γ⁻¹) γ⁻¹) (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ w)) := by
    rw [aux_eq_lem_1239, ← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel_right, inv_mul_cancel, aux_sym_122.aux_sym_324]
  rw [aux_eq_lem_259, e2, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at u1
  have aux_sym_3055 := ((aux_iff_lem_1557 q _ _).1 u.1).2
  obtain ⟨w', aux_sym_2416, aux_sym_9490⟩ := t.ge (show aux_sym_47 γ w ∈ _ from ⟨aux_sym_122.aux_sym_7798 g aux_sym_3055, by simpa using sub_mem m'.2 ((aux_sym_8244 _ _).1 u1).2⟩)
  have := congrArg (aux_sym_47 γ⁻¹) aux_sym_9490
  rw [← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324, aux_sym_122.aux_sym_324] at this
  exact aux_subset_lem_45 hm (this ▸ aux_sym_2416)
end
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {p z : B.P r} (a : AuxStruct182) (l1 : finrankDef_40) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲)
theorem aux_lem_27392 {l : B.L r} {N N' : ℕ} (h : aux_sym_1601 l N) (u : N ≤ N') : aux_sym_1601 l N' := ⟨aux_sym_2832.aux_lem_21235 h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def auxDef_1691 {B₂ : AuxNs6218 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : aux_sym_2832.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, aux_sym_7570 l (aux_sym_4775 e s p) ∧ aux_sym_1601 l N ∧ ∀ z ∈ B.X r, aux_sym_7570 l (aux_sym_4775 e s z) → z ∈ aux_sym_179 (aux_sym_2974 𝔲 p) p
include a l1 aux_sym_4960
theorem aux_sym_1626 (h : p ∈ B.X r) (u : z ∈ aux_sym_179 (aux_sym_2974 𝔲 p) p) (m : aux_sym_5355 (aux_sym_2974 𝔲 p) p ≤ aux_sym_5355 (aux_sym_2974 𝔲 z) z) : aux_sym_179 (aux_sym_2974 𝔲 p) p = aux_sym_179 (aux_sym_2974 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 aux_sym_4960 p h).1
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := aux_le_lem_6824 (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← aux_sym_6544]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 aux_sym_4960 z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, aux_sym_1186])).antisymm (aux_subset_lem_144 le)
theorem aux_lem_13670 (h : p ∈ B.X r) (u : z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p) : z ∈ B.X r ∧ aux_sym_179 (aux_sym_2974 𝔲 z) z = aux_sym_179 (aux_sym_2974 𝔲 p) p ∧
    aux_sym_5355 (aux_sym_2974 𝔲 z) z = aux_sym_5355 (aux_sym_2974 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, z ∈ aux_sym_179 (aux_sym_2974 𝔲 p) p ∧ aux_sym_2974 𝔲 z ≤ aux_sym_2974 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => aux_le_lem_6824 a ((((L _ p).1 ((l1 g r B).1 𝔲 aux_sym_4960 p h).1).2 z).1 v) le_sup_right).2
      (aux_subset_lem_144 ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 aux_sym_4960 p h).2.1
  rw [(k p h z u).2.antisymm (k z (aux_sym_6544 u) p ((aux_sym_1186 z u).2.1.ge n1)).2]
  obtain ⟨-, aux_sym_9071, aux_sym_9878, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 aux_sym_4960 p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨aux_sym_6544 u, aux_sym_9071, aux_sym_9878⟩
theorem aux_sym_8017 (x : AuxStruct44) (y : AuxStruct119) (aux_sym_8424 : auxDef_6380) (two : aux_sym_7009) {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : aux_sym_2902.auxDef_688 e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 → aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s) → ∀ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p,
      ∀ γ₁ γ, AuxNs3229 γ₁ → AuxNs3229 γ → ∀ δ₁ ∈ B.D.aux_sym_5807 3, ∀ δ ∈ B.D.aux_sym_5807 3, auxDef_1691 e 𝔲 (aux_sym_192 γ₁ δ₁ s) ((N + 2) ^ c) (aux_sym_192 γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := aux_le_lem_9346 q₂ x y.aux_sym_10448
  obtain ⟨-, c', aux_sym_8248⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, aux_sym_1524⟩ := aux_sym_2832.N.aux_iff_lem_1099 (g := g) a.G a.l aux_sym_4960 g r
  obtain ⟨k, hk⟩ := aux_decl_11 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, aux_sym_8244⟩, aux_sym_10718⟩ := hc N _ _ nb
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_8248 G
  obtain ⟨n₂, aux_sym_10939, u4⟩ := u1 _ _ (aux_lem_4423 g1) aux_sym_8244
  obtain ⟨𝔥, h1, h2⟩ := aux_sym_1524 𝔮 _ n a1 a2
  obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_lem_13670 a l1 aux_sym_4960 hp hz
  have aux_sym_8407 : aux_sym_7570 (𝔥, U) (aux_sym_4775 e s z) := (aux_sym_8753 𝔥 s z).2 ⟨(h2 _ hs.1 _ aux_sym_7014.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (aux_lem_2528.le hz.2.2)]⟩
  have aux_sym_6691 : aux_sym_1601 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨aux_sym_2832.aux_lem_21235 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((aux_sym_10939.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.fld_172 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, aux_sym_192 γ₂ (aux_sym_352 e δ₁ δ) (aux_sym_4775 e s w) = aux_sym_4775 e (aux_sym_192 γ₁ δ₁ s) (aux_sym_192 γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (aux_eq_lem_1239 _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (aux_sym_8424 _ (r + r) B₂).1 γ₂ i₂ _ ((aux_iff_lem_81 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, aux_sym_6544⟩ := (L _ _).1 aux_sym_8407
  obtain ⟨-, aux_sym_9222, aux_sym_8421, -⟩ := t2 _ n1
  refine ⟨l, e2 z aux_sym_7014 ▸ aux_sym_9222 aux_sym_8407, t1 _ aux_sym_6691, fun w h u => ?_⟩
  have aux_sym_3055 := (aux_eq_lem_825 aux_sym_8424 l1 aux_sym_4960 (aux_sym_2832.aux_lem_7420 a.l i) (inv_mem d) h).1
  have aux_sym_2416 := aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at aux_sym_2416
  obtain ⟨v, v1, v2⟩ := aux_sym_8421.ge ((((L _ _).1 (aux_sym_9222 aux_sym_8407)).2 _).2 u)
  have v3 := congrArg (aux_sym_192 γ₂⁻¹ (aux_sym_352 e δ₁ δ)⁻¹) v2
  rw [aux_lem_25809 a i₂ _ (((L _ _).2 n1).2.1 v1), ← aux_sym_2416, ← e2 _ aux_sym_3055, aux_lem_25809 a i₂ _ ⟨((a.l.fld_172 g r g r).1 _ _).1.2 ⟨hs.1, aux_sym_3055.1⟩,
    (aux_iff_lem_1557 q _ _).2 ⟨hs.2, aux_sym_3055.2⟩⟩] at v3
  obtain ⟨aux_sym_5719, aux_sym_3314⟩ := (aux_sym_8753 𝔥 s _).1 (v3 ▸ (aux_sym_6544 v).1 v1)
  obtain ⟨T, v6, h_step_35123⟩ := (h2 _ hs.1 _ aux_sym_3055.1).1 aux_sym_5719
  refine (aux_eq_lem_825 aux_sym_8424 l1 aux_sym_4960 i d aux_sym_7014).2.1.le ⟨_, aux_sym_619.ge ⟨⟨aux_sym_3055.1, ?_⟩, aux_sym_10718 _ aux_sym_3314⟩, aux_sym_2416⟩
  simpa [aux_sym_2974] using sub_mem (a3 _ (aux_sym_2832.aux_mem_lem_1481 _ hs.1) T v6.1 h_step_35123).2 (aux_sym_2832.aux_lem_27600 le_sup_right v6.2)
end AuxNs1671.J
