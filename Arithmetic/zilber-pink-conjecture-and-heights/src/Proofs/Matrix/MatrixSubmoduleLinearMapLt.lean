import Proofs.Matrix.MatrixDetSubmoduleDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.A
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module
open NormedSpace (exp)
open E (aux_sym_274 aux_sym_3254 aux_sym_7106)
open aux_sym_2639 (aux_sym_6650 submodulePrimeCoprimeDef)
open E.PadicMatrixNs (aux_decl_187 of_subgroup_lem_16 aux_sym_3340)
open aux_sym_7836 (aux_sym_3395)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n}

theorem aux_lem_11453 (mk : aux_sym_2206 n) {Q : aux_sym_5046 n ℤ} (hQ : (aux_sym_364 ℝ Q).PosDef) {s s' : aux_sym_5046 n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * aux_sym_364 ℚ_[l] Q * s = aux_sym_364 ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], aux_sym_5046 n R → aux_sym_5046 n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', AuxStruct101 S e → AuxStruct101 S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (aux_sym_2616 : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : aux_sym_5046 n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ AuxStruct101 (aux_sym_5249 l) (g * e') ∧ AuxStruct101 (aux_sym_5249 l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * aux_decl_38 ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := aux_sym_27 (l := l) mk hQ
  have aux_sym_10199 : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (aux_sym_10199 k) (inv_pow' q k)
  obtain ⟨X, -, φ, aux_sym_1403, tt⟩ := (isCompact_closedBall (0 : aux_sym_5046 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * aux_decl_38 ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ AuxStruct50 (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := eq_of_norm_lem_14 (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (padic_norm_iff_lem_2.1 (G k).b) (padic_norm_iff_lem_2.1 (G k).b') p
      rw [← aux_sym_2616 k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (aux_sym_10199 k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (aux_sym_1403 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((aux_sym_10648 (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (aux_decl_38 _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, aux_sym_10199, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem aux_lem_4006 (𝒩 : Submodule ℚ_[l] (aux_sym_5046 n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → aux_sym_5046 n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem aux_eq_zero_lem_969 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {w : aux_sym_5046 n ℚ_[l]} (a : aux_sym_10576 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (aux_sym_5046 n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (aux_sym_5046 n ℚ_[l]), w ∈ G → aux_sym_6854 l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, aux_sym_10576 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := aux_sym_6360 (l := l) d
  obtain ⟨y, rfl⟩ := E.PadicMatrixNs.aux_sym_1508 aux_sym_5952 X _ b (fun k => ⟨pow_ne_zero k aux_sym_7933, by rw [a1]; exact aux_lem_987 a _⟩) aux_sym_10808 a2
  refine ⟨y, fun 𝒩 h => aux_lem_4006 𝒩 (fun k => ⟨pow_ne_zero k aux_sym_7933, by rw [a1]; exact h _⟩) a2,
    fun G m => aux_sym_6854.of_tendsto_nhds_lem_21 (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => aux_sym_1149 d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem aux_lem_8759 {V : aux_sym_6650 n ℚ_[l]} {A : aux_sym_5046 n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (aux_sym_6457 inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, aux_sym_5223⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, aux_sym_7331, rfl⟩ := e.ge my
  replace aux_sym_5223 : A *ᵥ A *ᵥ z = A *ᵥ x := aux_sym_5223
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, aux_sym_7331⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, aux_sym_5223] at d
  exact ⟨z, le aux_sym_7331, d.trans ((mul_le_mul_of_nonneg_left (norm_le_lem_195 A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, aux_sym_5223, sub_self]⟩

section
variable {π π' : aux_sym_5046 n ℚ_[l]}
theorem aux_lem_18617 {W : aux_sym_6650 n ℚ_[l]} {v : aux_sym_5046 n ℚ_[l]} (h : aux_sym_4774 L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ aux_sym_8611 π π') : aux_sym_2832 L π π' v :=
  aux_sym_8894.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := aux_sym_8611 π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def aux_sym_1100 (ζ : aux_sym_5046 n ℚ_[l]) : Prop := aux_sym_2832 L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, aux_sym_2832 L π π' g → g * ζ = ζ * g
theorem aux_sym_1100.aux_decl_130 {ζ : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1100 L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', aux_sym_1100 L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := aux_lem_8628 (h.2.1.trans_lt (pow_lt_one₀ aux_sym_6612.le aux_decl_167 two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.aux_decl_130 i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (aux_sym_10648 b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem aux_sym_1100.aux_sym_62 : aux_sym_1100 L π π' 1 := ⟨aux_sym_2832.aux_sym_62, by simp, by simp⟩
variable (L π π') in
def aux_sym_7331 (H : Submonoid (aux_sym_5046 n ℚ_[l])) : Submonoid (aux_sym_5046 n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, aux_sym_2832 L π π' α ∧ ∃ ζ, aux_sym_1100 L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, aux_sym_2832.aux_sym_62, 1, aux_sym_1100.aux_sym_62, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact aux_sym_6326 ((aux_sym_1545 z.aux_decl_130.1 _).trans z'.2.1) z.2.1
theorem of_submonoid_lem_2 (H : Submonoid (aux_sym_5046 n ℚ_[l])) {c : aux_sym_3583 n ℚ_[l]} (li : ad L ℚ_[l] c ∈ aux_sym_8611 π π') (f : π' *ᵥ c = c) :
    aux_sym_6854 l (aux_sym_7331 L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (aux_sym_6612 (l := l)) 2
  filter_upwards [aux_decl_442 (l := l) ‖c‖ p2, aux_decl_442 (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k aux_sym_5336 aux_sym_5555
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k aux_sym_7933
  obtain ⟨h, -, r, aux_sym_5656, b⟩ := norm_exp_le_lem_37 (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact aux_sym_5336.le)
  have aux_sym_2730 : ∀ {p p' : aux_sym_5046 n ℚ_[l]}, ad L ℚ_[l] c ∈ aux_sym_8611 p p' → aux_sym_2832 L p p' _ := fun m => aux_lem_18617 h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [aux_sym_8511]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, aux_sym_2832.aux_sym_62, _, ⟨aux_sym_2730 li, norm_le_lem_327 h, fun g a =>
    (aux_sym_2730 (p := g) (p' := 0) ⟨by rw [a.1 c, a.aux_sym_35 f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, aux_sym_5656, smul_add, smul_inv_smul₀ t0, aux_sym_8511, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at aux_sym_5555
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left aux_sym_5555 (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem norm_le_lem_148 {ζ : aux_sym_5046 n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := aux_sym_6612 (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le aux_decl_167.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := aux_le_lem_9885 (ih.trans (pow_le_one₀ p0.le aux_decl_167.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact aux_sym_6326 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le aux_decl_167.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem aux_iff_lem_611 {D : AuxStruct54} {M : ℕ} {γ : aux_sym_5527 D.n} : γ ∈ D.aux_sym_5807 M ↔ γ ∈ D.aux_sym_5807 1 ∧ aux_sym_364 (ZMod M) γ.1 = 1 := by
  rw [(aux_lem_8125 D M).1, (aux_lem_8125 D 1).1, ← sub_eq_zero, ← map_one (aux_sym_364 (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : AuxStruct54} {π π' : aux_sym_5046 D.n ℚ} (r : AuxNs297 D.L π π')
include r
theorem norm_le_of_submodule_lem_3 {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.aux_sym_5807 3, aux_sym_2832 D.L π π' (aux_sym_7426 ℚ γ) ∧ A = aux_sym_7426 ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ aux_sym_7331 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') (aux_decl_187 l (D.aux_sym_5807 M)), ‖g' - g‖ < ε' := by
  have h_step_34343 : ∀ S : Submodule ℚ_[l] (aux_sym_5046 D.n ℚ_[l]), (∀ γ ∈ D.aux_sym_5807 3, aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') (aux_sym_7426 ℚ_[l] γ) → aux_sym_7426 ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (aux_decl_38 ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (aux_sym_5248 D.L ℚ_[l] ∘ₗ (aux_decl_38 ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (aux_decl_38 ℚ_[l] π *ᵥ _) ∈ S
      rw [aux_sym_2992, ← aux_eq_lem_672]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : aux_decl_38 ℚ_[l] (aux_sym_7426 ℚ γ) = aux_sym_7426 ℚ_[l] γ := aux_eq_lem_12512 γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [aux_eq_lem_5473]; exact S.smul_mem _ a) ((aux_sym_4674 (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize aux_decl_38 ℚ_[l] π = P at r h_step_34343 ⊢
  generalize aux_decl_38 ℚ_[l] π' = P' at r h_step_34343 ⊢
  have u := det_ne_zero_lem_7 (R := ℚ_[l]) D.mem
  have aux_sym_5404 := of_subgroup_lem_16 (l := l) (D.aux_sym_5807 3)
  have aux_sym_1524 : ∀ g ∈ aux_sym_7331 D.L P P' (aux_decl_187 l (D.aux_sym_5807 M)), aux_sym_2832 D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have aux_sym_2926 : aux_sym_5701 (aux_sym_7331 D.L P P' (aux_decl_187 l (D.aux_sym_5807 M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := of_subgroup_lem_16 _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.aux_decl_130
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.aux_decl_130 i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(aux_sym_1545 b _).trans b', _, ⟨α', m', a.aux_decl_130 i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : aux_sym_6650 D.n ℚ_[l], ∀ x, x ∈ W ↔ aux_sym_6854 l (aux_sym_7331 D.L P P' (aux_decl_187 l (D.aux_sym_5807 M))) (ad D.L ℚ_[l] x) :=
    ⟨(aux_decl_380 l _).comap (aux_sym_5248 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ aux_sym_3340 (W : Set (aux_sym_3583 D.n ℚ_[l])) W := h_step_34343 _ fun γ m a x aux_sym_4537 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) aux_sym_4537
    rw [a.1.aux_eq_lem_13733 (aux_eq_lem_10532 γ).1]
    filter_upwards [(hW x).1 aux_sym_4537 ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have aux_sym_5436 := a.aux_decl_130 (aux_eq_lem_10532 γ).1
    have m1 := aux_sym_10111 (one_dvd 3) m
    refine ⟨aux_sym_7426 ℚ_[l] γ * b * aux_sym_7426 ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, aux_iff_lem_611.2 ⟨mul_mem (mul_mem m1 (aux_iff_lem_611.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (aux_iff_lem_611.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [aux_eq_lem_4990, aux_eq_lem_4990]⟩, (a.mul a').mul aux_sym_5436, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ aux_sym_5436, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (aux_eq_lem_10532 γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((aux_sym_10648 (aux_sym_5404 _ ⟨_, inv_mem m, rfl⟩).1 _).trans (aux_sym_1545 (aux_sym_5404 _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have aux_sym_4323 : ∀ y, ad D.L ℚ_[l] y ∈ aux_sym_8611 P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (of_submonoid_lem_2 _ (by
    rw [aux_sym_6328]; exact sub_mem li (r.aux_lem_260 (r.pp y))) (r.aux_sym_5107 _ (r.aux_sym_47 li.1)))
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b aux_sym_9404 => by
    have aux_sym_5555 : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ aux_sym_3340 {P *ᵥ b} ⊥ := h_step_34343 _ fun γ m a x aux_sym_4537 => by
      obtain rfl : x = P *ᵥ b := aux_sym_4537
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, aux_sym_3⟩ : ∃ i, 0 < i ∧ aux_sym_7426 ℚ_[l] γ ^ i ∈ aux_decl_187 l (D.aux_sym_5807 M) := ⟨Nat.card (aux_sym_5046 D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        aux_iff_lem_611.2 ⟨pow_mem (aux_sym_10111 (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (aux_sym_364 (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (aux_sym_364 ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, aux_sym_3336, aux_sym_8253⟩ := aux_sym_9569 (of_subgroup_lem_16 _) aux_sym_3 (pow_pos (aux_sym_6612 (l := l)) 2)
      have aux_sym_10368 := (a.pow i).pow j
      obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := aux_eq_zero_lem_969 D.mem aux_sym_10368.1 aux_sym_8253.le
      have li := aux_sym_3055 (aux_sym_8611 P P').toSubmodule fun m => (aux_sym_8894.1 (aux_sym_10368.pow m)).2
      have aux_sym_4542 : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (aux_sym_2416 _ ⟨_, pow_mem aux_sym_3 j, aux_sym_10368, 1, aux_sym_1100.aux_sym_62, (mul_one _).symm⟩)) (aux_sym_4323 w li)
      have e2 := aux_sym_9490 (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact aux_eq_zero_lem_341 u fun x => by
          rw [← r.aux_decl_12, ← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_lem_10312, neg_dotProduct, (aux_sym_9003 _ b).1 aux_sym_9404 _ ⟨id x _ aux_sym_4542, r.aux_decl_27 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((aux_lem_8125 D 3).1 γ).1 m).2
      have aux_sym_7858 : γ.1 - 1 = (3 : ℤ) • (of A : aux_sym_5046 D.n ℤ) := Matrix.ext fun p q => hA p q
      have aux_sym_755 := E.PadicMatrixNs.aux_lem_14144 (P *ᵥ b) (i * j) (mul_pos i0 aux_sym_3336).ne' (of A) (by
        rw [← aux_sym_7858, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← aux_sym_7858, map_sub, map_one] at aux_sym_755
      exact aux_sym_755
    rw [← r.pp, ← r.aux_sym_5107 (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, aux_eq_lem_10312, show _ *ᵥ P *ᵥ b = 0 from aux_sym_5555 y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.AuxNs4262.aux_sym_10587 (l := l) aux_sym_2926 {g | aux_sym_2832 D.L P P' g} (fun g m x aux_sym_4537 => (aux_sym_1524 g m).mul aux_sym_4537) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.PadicMatrixNs.aux_sym_1508 D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := aux_lem_4006 (aux_sym_8611 P P').toSubmodule (fun i => ⟨(h1 i).1, (aux_sym_8894.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (aux_sym_4323 y li) ((aux_sym_6212 (W ⊓ LinearMap.range P.mulVecLin)).le ((aux_sym_9003 _ _).2 fun x aux_sym_4537 => ?_)).1
  rw [← r.aux_decl_12, z x aux_sym_4537, zero_dotProduct]

theorem norm_lt_of_coprime_lem (mk : aux_sym_2206 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : aux_sym_3583 D.n ℚ} {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X)
    (aux_sym_4826 : ad D.L ℚ t * π = π * ad D.L ℚ t) (aux_sym_8270 : ad D.L ℝ x * aux_decl_38 ℝ π = aux_decl_38 ℝ π * ad D.L ℝ x)
    (aux_sym_4382 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : aux_sym_5046 D.n ℚ_[l]} (i : s * s' = 1) (a : aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') s)
    (h : ∀ z, aux_decl_38 ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', aux_decl_38 ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ aux_sym_3254 D l M, ∃ (j : ℕ) (w : aux_sym_5046 D.n ℚ_[l]), 0 < j ∧ aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      aux_decl_38 ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, aux_sym_2418⟩ := aux_ne_zero_lem_85 π
  obtain ⟨c₂, P', c2, h_step_27128⟩ := aux_ne_zero_lem_85 π'
  have aux_sym_6521 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_step_49388 : ∀ (K : Type) [Field K] [CharZero K], aux_sym_364 K (-(aux_sym_9261 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(aux_sym_9261 D.L K * aux_sym_2332 D.L fun i => (t i : K)) := fun K _ _ => by
    have := aux_eq_lem_10227 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, aux_lem_22779, aux_lem_22779, map_one, map_pow, aux_eq_lem_6327, this, aux_sym_6521, aux_sym_8511, aux_sym_2332, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have aux_sym_4428 : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ aux_decl_38 K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← aux_eq_lem_672, ← map_mul, aux_sym_4826, map_mul, aux_eq_lem_672, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, aux_sym_2832 D.L (aux_decl_38 K π) (aux_decl_38 K π') g → ad D.L K z * aux_decl_38 K π = aux_decl_38 K π * ad D.L K z →
      g *ᵥ aux_decl_38 K π *ᵥ z = aux_decl_38 K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.aux_sym_35 ((r.map K).aux_sym_5107 _ ((r.map K).aux_sym_47 c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have aux_sym_1168 := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← aux_eq_lem_672, ← map_mul, aux_sym_4826, map_mul]) (h _ (aux_sym_1168.pp _) (aux_sym_4428 _ _ (aux_sym_6513 _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos aux_sym_6612 2
  obtain ⟨E, E', G, G', k, j, aux_sym_3336, h_step_38355, h_step_49723, aux_sym_7014, aux_sym_619, aux_sym_8653, aux_sym_1254⟩ := aux_lem_11453 (l := l) mk
    (Q := -(aux_sym_9261 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_step_49388]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := aux_sym_10576.aux_sym_2332 (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [h_step_49388, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.aux_sym_9261 i])
    (fun R _ e e' => Sum.elim (aux_sym_10990 D.L T e e') (Sum.elim (fun p : _ × _ => (e' * aux_sym_364 R P * e) p.1 p.2)
      fun p : _ × _ => (e' * aux_sym_364 R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [aux_mem_lem_2282 m m' p, ((m'.mul (AuxStruct101.int P)).mul m) _ _, (m'.mul (AuxStruct101.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [eq_of_ring_hom_lem_105 f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have aux_sym_10199 := pow_mul_pow_eq_one k i'
      have b := (a.aux_decl_130 i).pow k
      have e1 : u' * s' ^ k * aux_sym_364 ℚ_[l] P * (s ^ k * u) = u' * aux_sym_364 ℚ_[l] P * u := by
        rw [← aux_eq_lem_12512, aux_sym_2418, aux_eq_lem_5473, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), aux_sym_10199, one_mul]
      have e2 : u' * s' ^ k * aux_sym_364 ℚ_[l] P' = u' * aux_sym_364 ℚ_[l] P' := by
        rw [← aux_eq_lem_12512, h_step_27128, aux_eq_lem_5473, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (aux_eq_lem_8490 (aux_lem_987 a.1 k) aux_sym_10199 (aux_sym_8818 (by rw [aux_sym_6521, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨h_step_39366, h_step_29505⟩ := aux_eq_lem_10277 (L := D.L) (T := T) h_step_38355 h_step_49723 (funext fun p => congrFun aux_sym_8653 (.inl p))
  have e1 : E' * aux_sym_364 ℚ P * E = G' * aux_sym_364 ℚ P * G := Matrix.ext fun p q => congrFun aux_sym_8653 (.inr (.inl (p, q)))
  have e2 : E' * aux_sym_364 ℚ P' = G' * aux_sym_364 ℚ P' := Matrix.ext fun p q => congrFun aux_sym_8653 (.inr (.inr (p, q)))
  have aux_sym_1850 : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 h_step_38355, one_mul, h_step_49723]
  have aux_sym_7526 : aux_sym_2832 D.L π π' (G * E') := by
    refine ⟨h_step_39366, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, h_step_38355, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← aux_sym_2418]
      rw [mul_assoc, this, ← mul_assoc, h_step_49723, one_mul]
    · simp only [← mul_smul_comm, ← h_step_27128]
      rw [mul_assoc, e2, ← mul_assoc, h_step_49723, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, aux_sym_8790⟩ : ∃ w, w = s' ^ (k + j) * aux_decl_38 ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← aux_sym_8790] at aux_sym_1254
  have h_step_27955 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_step_46741 : τ *ᵥ t = t := by
    rw [aux_sym_6521, mulVec_smul] at h_step_29505
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_step_29505
  have aux_sym_7481 : aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') w := aux_sym_8790 ▸ (((a.aux_decl_130 i).pow _).mul (aux_sym_7526.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [aux_sym_8790, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_8818 st, aux_sym_2992, h_step_46741, aux_sym_8818 h_step_27955]
  obtain ⟨y, aux_sym_3129, -, y2, h_step_28263⟩ := aux_eq_zero_lem_969 D.mem aux_sym_7481.1 (aux_sym_1254.trans_le (min_le_right _ _)).le
  have li := aux_sym_3129 (aux_sym_8611 _ _).toSubmodule fun m => (aux_sym_8894.1 (aux_sym_7481.pow m)).2
  have aux_sym_2778 := h _ (aux_sym_1168.pp y) (aux_sym_4428 _ _ ((aux_eq_lem_10312 _ y).trans (neg_eq_zero.2 (aux_sym_3129 (aux_sym_3340 {fun i => (t i : ℚ_[l])} ⊥) (fun m z aux_sym_7331 => by
    rw [Set.mem_singleton_iff.1 aux_sym_7331, sub_mulVec, aux_sym_8818 wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (h_step_28263 s a.1 (fx _ s y a li.1 aux_sym_2778.1)).symm
  have h_step_19898 : aux_decl_38 ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = aux_decl_38 ℚ_[l] τ := by
      rw [aux_sym_8790, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := aux_eq_lem_10272 (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have aux_sym_5336 := aux_sym_4428 ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← aux_eq_lem_672, aux_sym_2992, hz]; exact funext fun _ => Rat.cast_zero)
    have aux_sym_5555 := aux_sym_2992 (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← aux_sym_2992, h_step_19898, ← mulVec_mulVec, y2 _ ((aux_sym_1168.act' li.1 (aux_sym_1168.pp _)).symm.trans (aux_sym_2778.2 _ (aux_sym_1168.pp _) aux_sym_5336)),
      aux_sym_8818 (h _ (aux_sym_1168.pp _) aux_sym_5336).1, aux_sym_2992] at aux_sym_5555
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun aux_sym_5555 i).symm
  have h_step_44867 : aux_decl_38 ℝ τ *ᵥ x = x := fx ℝ _ x (aux_sym_7526.map ℝ) aux_sym_8270 (by
    have := congrArg (fun A => aux_decl_38 ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, aux_eq_lem_672, ← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_4382, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := lt_of_coprime_lem M0 c aux_sym_1850 aux_sym_7014 aux_sym_619
  have im := pow_mul_pow_eq_one m aux_sym_1850
  have fx' : aux_decl_38 ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact aux_sym_8818 h_step_44867 m
  refine ⟨τ ^ m, ⟨⟨aux_lem_987 h_step_39366 m, fun z hz => ?_⟩, aux_lem_29958 (Fact.out : l.Prime).pos im (of_subring_lem_11 aux_sym_7014 m) (of_subring_lem_11 aux_sym_619 m), hm⟩, j * m, w ^ m,
    mul_pos aux_sym_3336 m0, aux_sym_7481.pow m, (norm_le_lem_315 ((aux_sym_1254.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ aux_sym_6612.le aux_decl_167.le)) m).trans_lt
      (aux_sym_1254.trans_le (min_le_left _ _)), by rw [map_pow, h_step_19898, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.aux_mem_lem_1171 (of_ring_hom_lem_115 (Rat.castHom ℝ) (aux_lem_987 h_step_39366 m)) (g' := aux_decl_38 ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end aux_sym_6671.aux_sym_3065.A
