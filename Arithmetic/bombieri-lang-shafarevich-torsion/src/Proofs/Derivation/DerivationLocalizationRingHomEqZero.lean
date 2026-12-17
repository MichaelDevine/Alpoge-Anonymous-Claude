module
public import Proofs.Derivation.DerivationMvpolyMatrix47
public import Proofs.Measure.MeasureMatrixDetEq

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open AuxNs1443 AuxNs2540

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}

private theorem eq_zero_of_derivation_lem_50 {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem alg_hom_ne_zero_lem_30 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : AuxNs4935 F B) (a : Fin g) :
    algebraMap B K (π.aux_sym_257 a) ≠ 0 ∧ F.scale (algebraMap B K (π.aux_sym_257 a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.fld_1433 + g * F.fld_2171) *
        algebraMap B K (π.aux_sym_257 a) := by
  have hm : algebraMap B K (π.fld_1200.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.aux_sym_4906, ← IsScalarTower.algebraMap_apply]
  unfold AuxNs4935.aux_sym_257 auxDef_9852
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (aux_lem_19521 R K g F B π).1 π.base⟩
    have := π.fld_1266.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem aux_ne_zero_lem_527 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : AuxNs4935 F B) (hg : 0 < g) (hc : F.fld_2171 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (aux_lem_19521 R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.fld_1266.map (algebraMap B K)
  rw [π.aux_sym_4906, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem aux_mem_lem_536 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : AuxNs4935 F B) {𝒟 : auxDef_12311 F B T}
    (hs : π.AuxNs1447 𝒟) {Γ : 𝒟.RingHomAlgHomIUnionStruct} (hΓ : algHomDef_148 Γ) (hg : 0 < g)
    (hc : F.fld_2171 = 1) (a : Fin g) {d : ℤ} {v : aux_sym_2624 B F.coord} (aux_sym_6589 : v ∈ Γ.degree d) :
    𝒟.derivation_fld a v ∈ Γ.degree (d + auxDef_13243 F a) := by
  rw [hΓ.2] at aux_sym_6589 ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have aux_sym_9897 := (aux_lem_19521 R K g F B π).2 π.base a (v : K)
  rw [aux_sym_6589, Derivation.leibniz, eq_zero_of_derivation_lem_50, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (alg_hom_ne_zero_lem_30 π a).2] at aux_sym_9897
  have h2 := aux_ne_zero_lem_527 π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (alg_hom_ne_zero_lem_30 π a).1)
  rw [aux_sym_9897]
  simp only [← zpow_natCast]
  have aux_sym_4200 : (2 : K) ^ ((F.fld_1433 + (g - 1) * F.fld_2171 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.fld_1433 + g * F.fld_2171 : ℕ)) : ℤ) *
        2 ^ (d + auxDef_13243 F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold auxDef_13243
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.aux_sym_257 a) * ((𝒟.derivation_fld a v : aux_sym_2624 B F.coord) : K)) * aux_sym_4200

private theorem sum_eq_of_ring_hom_lem_8 {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem alg_hom_eq_of_sum_lem_3 {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.AuxNs353 k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem localization_alg_hom_eq_lem_2 (P : AuxNs6725 ρ h (FractionRing ρ.Red)) (Γ : P.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct)
    (hΓ : letI := P.algebra; algHomDef_148 (𝒟 := P.aux_sym_3970) Γ) (hg : 0 < g)
    (hc : F.fld_2171 = 1) (t : kˣ) (φ : P.aux_decl_200.AuxNs6431 Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ auxDef_13243 F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ auxDef_13243 F a)) •
        P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a v) := by
    intro v
    have aux_sym_6589 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.i_union_fld]; trivial
    induction aux_sym_6589 using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.sum_fld_2 b (P.aux_decl_200.aux_sym_3970.red x)
      have hfr : ∀ a, P.aux_decl_200.aux_sym_3970.field a (P.aux_decl_200.aux_sym_3970.red x) =
          P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a x) := fun a => P.aux_decl_200.aux_sym_3970.fld_181 a x
      rw [φ.fld_2482 d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.aux_decl_200.aux_sym_3970.field a (P.aux_decl_200.aux_sym_3970.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + auxDef_13243 F a)) •
            P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a x)) := fun a _ => by
        rw [hfr, φ.fld_2482 _ _ (by
          letI := P.algebra
          exact aux_mem_lem_536 P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have h_step_32637 : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld b x)) := by
            rw [smul_smul, h_step_32637, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ auxDef_13243 F a)) * h_step_32637
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a (x + y)) =
          P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a x) + P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.aux_decl_200.aux_sym_3970.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.aux_decl_200.aux_sym_3970.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.aux_decl_200.aux_sym_3970.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.aux_decl_200.aux_sym_3970.dual P.aux_decl_200.aux_sym_3970.origin a
  have h_step_23599 : ∀ a' : Fin g, ∑ i, P.aux_decl_200.aux_sym_3970.red (u i) * P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    sum_eq_of_ring_hom_lem_8 P.aux_decl_200.aux_sym_3970.red u _ _ (hw a')
  apply P.aux_decl_200.aux_sym_3970.injective
  refine (alg_hom_eq_of_sum_lem_3 (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ auxDef_13243 F a'))
    (fun a' i => P.aux_decl_200.aux_sym_3970.red (P.aux_decl_200.aux_sym_3970.derivation_fld a' (w i))) (fun i => P.aux_decl_200.aux_sym_3970.red (u i))
    a b h_step_23599 fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.aux_decl_200.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.aux_decl_200.Total).map_zero.symm

private theorem localization_alg_hom_lem_14 (P : AuxNs6725 ρ h (FractionRing ρ.Red))
    {Γ : P.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct} {t : kˣ} (φ : P.aux_decl_200.AuxNs6431 Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.aux_sym_9295 (P.aux_decl_200.aux_sym_3970.base (algebraMap R (aux_decl_45 K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.aux_decl_200.aux_sym_3970.base (algebraMap R (aux_decl_45 K h) r) := by
  letI := P.algebra
  have hb : P.aux_decl_200.aux_sym_3970.base (algebraMap R (aux_decl_45 K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.aux_sym_3970.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have aux_sym_8282 := φ.fld_1938 (ρ.red r)
  rw [φ.fld_1172 n _ (ρ.aux_sym_9511 n r hr)] at aux_sym_8282
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at aux_sym_8282
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at aux_sym_8282
  | erw [map_smul, Algebra.smul_def] at aux_sym_8282
  exact aux_sym_8282

private theorem localization_alg_hom_eq_zero_lem {E : Type} (ι : E → F.fld_1262)
    (P : AuxNs6725 ρ h (FractionRing ρ.Red)) {Γ : P.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct} {t : kˣ}
    (φ : P.aux_decl_200.AuxNs6431 Γ t) (e : E) (a : Fin g) :
    φ.aux_sym_9295 (P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.fld_1433 + g * F.fld_2171 else 0)) *
        P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e a) := by
  have hM := localization_alg_hom_lem_14 P φ
    ((aux_lem_19521 R K g F (aux_decl_45 K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold algHomDef_139 AuxNs4935.aux_sym_257 auxDef_9852
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.fld_1266
    rw [P.patch.aux_sym_4906] at hu ⊢
    have hW := localization_alg_hom_lem_14 P φ ((aux_lem_19521 R K g F (aux_decl_45 K h) P.patch).1 P.patch.base)
    have hXY : P.aux_decl_200.aux_sym_3970.base (Ring.inverse (algebraMap R (aux_decl_45 K h) (F.minor P.patch.base))) *
        P.aux_decl_200.aux_sym_3970.base (algebraMap R (aux_decl_45 K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.fld_1433 + g * F.fld_2171)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.aux_decl_200.aux_sym_3970.base (algebraMap R (aux_decl_45 K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have h_step_21165 := congrArg φ.aux_sym_9295 hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at h_step_21165
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left h_step_21165, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem aux_lem_28769 : localizationDef_8 := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-auxDef_13243 F a)) := fun a => by
    rw [← localization_alg_hom_eq_lem_2 P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -auxDef_13243 F i +
      (((if (i : ℕ) = 0 then F.fld_1433 + g * F.fld_2171 else 0 : ℕ)) : ℤ) = 1 := by
    unfold auxDef_13243
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.aux_sym_9295 (P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, localization_alg_hom_eq_zero_lem ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end aux_sym_5167.aux_sym_6953.AuxNs6656
