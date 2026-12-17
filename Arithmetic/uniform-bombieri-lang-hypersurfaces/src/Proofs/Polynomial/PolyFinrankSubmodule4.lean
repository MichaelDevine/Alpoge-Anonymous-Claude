import Mathlib
import Proofs.Polynomial.Poly
import Proofs.Polynomial.PolyFinrankSubmoduleEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def polyLinearMapDef_6 {W : Type*} [AddCommGroup W] [Module L W] (aux_sym_1797 : L[X][X])
    (aux_sym_6886 : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × polySubmoduleDef_3 (L := L) r s) →ₗ[L] L[X][X] :=
  aux_sym_6886.comp (LinearMap.fst L W (polySubmoduleDef_3 r s)) - (LinearMap.mulLeft L aux_sym_1797).comp
    ((polySubmoduleDef_3 r s).subtype.comp (LinearMap.snd L W (polySubmoduleDef_3 r s)))

theorem poly_eq_of_linear_map_lem_2 {W : Type*} [AddCommGroup W] [Module L W] (aux_sym_1797 : L[X][X])
    (aux_sym_6886 : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × polySubmoduleDef_3 (L := L) r s) :
    polyLinearMapDef_6 aux_sym_1797 aux_sym_6886 r s x = aux_sym_6886 x.1 - aux_sym_1797 * (x.2 : L[X][X]) := rfl

noncomputable def polyLinearMapDef : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def polyLinearMapDef_7 (G : L[X][X]) (r s n : ℕ) :
    (polySubmoduleDef_3 (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((polySubmoduleDef_3 r s).subtype.comp (LinearMap.fst L _ _)) -
    polyLinearMapDef.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem poly_eq_lem_11 (G : L[X][X]) (r s n : ℕ) (c : polySubmoduleDef_3 (L := L) r s × degreeLT L n) :
    polyLinearMapDef_7 G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def auxDef_207 (aux_sym_1797 : L[X][X]) (r s : ℕ) : polySubmoduleDef_3 (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L aux_sym_1797).comp (polySubmoduleDef_3 r s).subtype

theorem poly_eq_lem_21 (aux_sym_1797 : L[X][X]) (r s : ℕ) (R : polySubmoduleDef_3 (L := L) r s) :
    auxDef_207 aux_sym_1797 r s R = aux_sym_1797 * (R : L[X][X]) := rfl

end C

theorem AuxNs335 {aux_sym_1797 : L[X][X]} (h_step_10452 : aux_sym_1797 ≠ 0) {p q : ℕ} (hp : aux_decl_550 aux_sym_1797 ≤ p) (hq : polyDef_208 aux_sym_1797 ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (aux_sym_6886 : W →ₗ[L] L[X][X])
    (hps : ∀ c, aux_sym_6886 c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - aux_decl_550 aux_sym_1797) * (q + 1 - polyDef_208 aux_sym_1797) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ aux_sym_1797 ∣ aux_sym_6886 c := by
  classical
  set a := aux_decl_550 aux_sym_1797
  set b := polyDef_208 aux_sym_1797
  have hmem : ∀ x : W × AuxNs604.C.polySubmoduleDef_3 (L := L) (p - a) (q - b),
      aux_sym_6886 x.1 - aux_sym_1797 * (x.2 : L[X][X]) ∈ AuxNs604.C.polySubmoduleDef_3 (L := L) p q := by
    intro x
    have h1 := AuxNs604.C.aux_mem_lem_1640 (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (AuxNs604.C.iff_of_poly_lem_24.mp x.2.2)
    have h2 := AuxNs604.C.aux_lem_19508 (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (AuxNs604.C.polySubmoduleDef_3 p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × AuxNs604.C.polySubmoduleDef_3 (L := L) (p - a) (q - b)) →ₗ[L]
      AuxNs604.C.polySubmoduleDef_3 (L := L) p q, ∀ x, (T x : L[X][X]) = aux_sym_6886 x.1 - aux_sym_1797 * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (AuxNs604.C.polyLinearMapDef_6 aux_sym_1797 aux_sym_6886 (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← AuxNs604.AuxNs195 (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, AuxNs604.AuxNs195] at hrn
  have aux_sym_5181 : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = aux_sym_7723 at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have aux_sym_8036 : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at aux_sym_5181
    exact lt_irrefl 0 aux_sym_5181
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  rw [LinearMap.mem_ker] at hx
  have hx' : aux_sym_6886 x.1 - aux_sym_1797 * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : aux_sym_1797 * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left h_step_10452
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem card_le_of_poly_finset_lem_4 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) (Z : Finset (L × L))
    (aux_sym_5944 : ∀ z ∈ Z, z ∈ auxDef_3113 aux_sym_1797) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * polyDef_208 aux_sym_1797 := by
  classical
  calc Z.card ≤ polyDef_208 aux_sym_1797 * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro aux_sym_7014 aux_sym_10234 aux_sym_619 hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at aux_sym_10234 hz2
          exact Prod.ext (aux_sym_10234.2.trans hz2.2.symm) h
        rw [← this]
        apply AuxNs604.C.card_le_lem_144 h_step_10452 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact aux_sym_5944 z hz
    _ ≤ polyDef_208 aux_sym_1797 * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * polyDef_208 aux_sym_1797 := Nat.mul_comm _ _

end C

theorem aux_sym_2246 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ aux_sym_1797 ∣ G) (Z : Finset (L × L))
    (aux_sym_5944 : ∀ z ∈ Z, z ∈ auxDef_3113 aux_sym_1797 ∧ z ∈ auxDef_3113 G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have aux_sym_4153 := h_step_10452.2.1
  have ham := h_step_10452.2.2.1
  have hb1 := h_step_10452.2.2.2.1
  have aux_sym_4348 := h_step_10452.2.2.2.2
  have hm : 1 ≤ m := aux_sym_4153.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with h_step_45057
    have h_step_41509 : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [h_step_41509, h, C_0]
      exact dvd_zero _
    have h_step_10762 : g.natDegree ≤ p := by
      have := hG.1
      rw [h_step_41509] at this
      unfold aux_decl_550 at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := AuxNs604.C.card_le_of_poly_finset_lem_4 h_step_10452 Z (fun z hz => (aux_sym_5944 z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (aux_sym_5944 z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [h_step_41509, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans h_step_10762
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 aux_sym_4348
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := aux_decl_550 aux_sym_1797 with h_step_6211
    set b := polyDef_208 aux_sym_1797 with h_step_42297
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨aux_sym_6886, h_step_31887⟩ : ∃ aux_sym_6886 : (AuxNs604.C.polySubmoduleDef_3 (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, aux_sym_6886 c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨AuxNs604.C.polyLinearMapDef_7 G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, aux_sym_6886 c ∈ box n (q + b - 1) := by
      intro c
      rw [h_step_31887]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := AuxNs604.C.aux_mem_lem_1640 (AuxNs604.C.iff_of_poly_lem_24.mp c.1.2) hG
        exact AuxNs604.C.aux_lem_19508 (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := AuxNs604.C.poly_mem_lem_20 (AuxNs604.C.poly_le_lem_82 c.2.2)
        exact AuxNs604.C.aux_lem_19508 le_rfl (Nat.zero_le _) this
      exact (AuxNs604.C.polySubmoduleDef_3 n (q + b - 1)).sub_mem h1 h2
    have h_step_44254 : Module.finrank L (AuxNs604.C.polySubmoduleDef_3 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, AuxNs604.AuxNs195, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (AuxNs604.C.polySubmoduleDef_3 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [h_step_44254]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have aux_sym_7858 : b - 1 + 1 = b := by omega
      rw [e1, e2, aux_sym_7858]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := AuxNs604.AuxNs335 (AuxNs604.C.AuxNs699.aux_sym_356 h_step_10452) (p := n) (q := q + b - 1) han (by omega) aux_sym_6886 hps hW
    rw [h_step_31887] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro h_step_12408
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [h_step_12408, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp h_step_10452.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra aux_sym_8036
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact aux_sym_8036 hS
          have := (AuxNs604.C.iff_of_poly_lem_24.mp c.1.2).2
          rw [hS, AuxNs604.C.eq_of_poly_lem_174 (AuxNs604.C.AuxNs699.aux_sym_356 h_step_10452) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using h_step_12408))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have h_step_55812 : aux_sym_1797.evalEval z.1 z.2 = 0 := (aux_sym_5944 z hz).1
      have h_step_7652 : G.evalEval z.1 z.2 = 0 := (aux_sym_5944 z hz).2
      rw [h_step_55812, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, h_step_7652, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := AuxNs604.C.card_le_of_poly_finset_lem_4 h_step_10452 Z (fun z hz => (aux_sym_5944 z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (AuxNs604.C.poly_le_lem_82 c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul aux_sym_4348 aux_sym_4348))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham aux_sym_4348))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def linearMapDef_64 (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem eq_of_poly_lem_212 (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    linearMapDef_64 Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def submoduleDef_64 (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (polySubmoduleDef_3 p q).map (linearMapDef_64 Z)

end C

theorem aux_sym_6164 {m k : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) {Z : Set (L × L)}
    (aux_sym_5944 : Z ⊆ auxDef_3113 aux_sym_1797) (aux_sym_10725 : Finset (L × L)) (aux_sym_1266 : (aux_sym_10725 : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < aux_sym_10725.card) (hk : m ≤ k) :
    (∀ f ∈ C.submoduleDef_64 Z k k, (∀ z : Z, (z : L × L) ∈ aux_sym_10725 → f z = 0) → f = 0) ∧
      Module.finrank L (C.submoduleDef_64 Z k k) = (aux_decl_550 aux_sym_1797 + polyDef_208 aux_sym_1797) * (k + 1) - aux_decl_550 aux_sym_1797 * polyDef_208 aux_sym_1797 := by
  classical
  have h_step_26806 : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ aux_sym_10725, z ∈ auxDef_3113 G) → aux_sym_1797 ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := AuxNs604.aux_sym_2246 h_step_10452 hG hnd aux_sym_10725 (fun z hz => ⟨aux_sym_5944 (aux_sym_1266 hz), h0 z hz⟩)
    have h2 : aux_sym_10725.card ≤ 2 * m ^ 2 * k := by
      calc aux_sym_10725.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have h_step_17180 : ∀ G : L[X][X], aux_sym_1797 ∣ G → ∀ z ∈ Z, z ∈ auxDef_3113 G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (aux_sym_1797 * R) = 0
    have h := aux_sym_5944 hz
    change aux_sym_1797.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := h_step_26806 G hG (fun z hz => h0 ⟨z, aux_sym_1266 hz⟩ hz)
    funext z
    exact h_step_17180 G hd z z.2
  · set a := aux_decl_550 aux_sym_1797
    set b := polyDef_208 aux_sym_1797
    have hak : a ≤ k := h_step_10452.2.2.1.trans hk
    have h_step_2843 : b ≤ k := h_step_10452.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : AuxNs604.C.polySubmoduleDef_3 (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = AuxNs604.C.linearMapDef_64 Z (G : L[X][X])) ∧ LinearMap.range T = AuxNs604.C.submoduleDef_64 Z k k :=
      ⟨(AuxNs604.C.linearMapDef_64 Z).comp (AuxNs604.C.polySubmoduleDef_3 k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : AuxNs604.C.polySubmoduleDef_3 (L := L) (k - a) (k - b),
        aux_sym_1797 * (R : L[X][X]) ∈ AuxNs604.C.polySubmoduleDef_3 (L := L) k k := by
      intro R
      have := AuxNs604.C.aux_mem_lem_1640 (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (AuxNs604.C.iff_of_poly_lem_24.mp R.2)
      exact AuxNs604.C.aux_lem_19508 (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : AuxNs604.C.polySubmoduleDef_3 (L := L) (k - a) (k - b) →ₗ[L]
        AuxNs604.C.polySubmoduleDef_3 (L := L) k k, ∀ R, (M R : L[X][X]) = aux_sym_1797 * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (AuxNs604.C.auxDef_207 aux_sym_1797 (k - a) (k - b)) hmem, fun R => rfl⟩
    have h_step_16985 : Function.Injective M := by
      intro R S h
      have h' : aux_sym_1797 * (R : L[X][X]) = aux_sym_1797 * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (AuxNs604.C.AuxNs699.aux_sym_356 h_step_10452) h')
    have aux_sym_5181 : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact h_step_17180 _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := h_step_26806 G (AuxNs604.C.iff_of_poly_lem_24.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, aux_sym_1266 hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, h_step_54421⟩ := AuxNs604.C.eq_of_poly_lem_182 (AuxNs604.C.AuxNs699.aux_sym_356 h_step_10452)
          (AuxNs604.C.iff_of_poly_lem_24.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact h_step_54421.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← aux_sym_5181, LinearMap.finrank_range_of_inj h_step_16985, AuxNs604.AuxNs195, AuxNs604.AuxNs195] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, h_step_2843] at hrn
    zify [hab]
    linear_combination hrn

end AuxNs604
