import Proofs.Matrix.MatrixLinearMapIdeal
import Proofs.Matrix.MatrixDetLocalRing2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {ν ν' h_step_47281 μ ρ : Fin l → ℤ} {Λ Λ' : AuxStruct24 l} {g g' : aux_sym_5046 n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem aux_mem_lem_2209 (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (aux_sym_2393 fun i a b c _ => Submonoid.mem_comap.2 (aux_sym_1708 φ h2 i c ▸ aux_mem_lem_1901 a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem aux_mem_lem_1440 (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (aux_sym_10381 fun ν u _ _ => Submonoid.mem_comap.2 (aux_sym_10593 φ ν u ▸ aux_mem_lem_1549 ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem aux_eq_lem_15807 (h2 : IsUnit (2 : R)) (s) (a : aux_sym_3583 n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => aux_sym_1708 _ h2 i _)
theorem aux_sym_8465.mem_of_submonoid_lem_2 (γ : aux_sym_8465 H R) {M : Submonoid (aux_sym_5046 n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ aux_sym_10408 H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ aux_sym_326 Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ aux_sym_326 Λ ρ 0).toList ↔ H.wt i ∈ aux_sym_326 Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.aux_sym_110 (aux_sym_10.aux_mem_lem_19 Λ) nd hs (γ.aux_sym_2245.1 hg)
  have := ((γ.map φ).aux_sym_110 (aux_sym_10.aux_mem_lem_19 Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (aux_eq_lem_15807 φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, aux_eq_lem_213]⟩
  exact aux_sym_10.aux_mem_lem_742 fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem AuxStruct77.aux_eq_lem_56 (γ : AuxStruct77 H R) (hg : g ∈ aux_sym_10408 H Λ ⊤ ρ) (h : g ∈ AuxStruct242 H R (aux_sym_10149 (-ρ))) : g = 1 :=
  sub_eq_zero.1 (aux_sym_9410 (γ.aux_sym_2245.1 hg).2 (sub_mem h (aux_mem_lem_911 (zero_mem (aux_sym_10149 (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem AuxStruct77.aux_eq_lem_4591 (γ : AuxStruct77 H R) {u t v : aux_sym_5046 n R} (hu : u ∈ aux_sym_10408 H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (aux_sym_6589 : v ∈ aux_sym_10408 H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.aux_lem_11867 aux_sym_6589
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.aux_eq_lem_56 v1 (e1 ▸ aux_mem_lem_1909 (γ.mem_of_subring_lem_8 hu) (aux_sym_5015 (aux_sym_10149 (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := aux_lem_10361 ht
  obtain rfl := γ.aux_eq_lem_56 hu (left_inv_eq_right_inv e1 t2 ▸ (aux_sym_5015 _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def aux_sym_8668 (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ aux_sym_1475 H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem aux_sym_8668.symm (h : aux_sym_8668 H Λ ν ν') : aux_sym_8668 H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := aux_le_lem_7429 a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem aux_sym_8668.trans (h : aux_sym_8668 H Λ ν ν') (h' : aux_sym_8668 H Λ ν' h_step_47281) : aux_sym_8668 H Λ ν h_step_47281 :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem aux_lem_19003 (h : Λ ≤ Λ') : aux_sym_1475 H Λ ≤ aux_sym_1475 H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem aux_lem_10987 (ω : aux_decl_845 l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.aux_sym_94 (σ : Std H) (Λ ρ ν) : ∃ ν', aux_sym_8668 H Λ ν' ν ∧ ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.aux_lem_12184 Λ ρ ν; let ⟨ν', c⟩ := aux_lem_10987 ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.aux_lem_26785 (σ : Std H) (h : aux_sym_8668 H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.aux_mem_lem_99 a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.aux_lem_16919 (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : aux_sym_8668 H Λ (ν - μ) (ν - μ')) :
    aux_sym_8668 H (aux_sym_1389 Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, aux_sym_8668 H (aux_sym_1389 Λ ν) η μ ∧ aux_sym_8668 H Λ (ν - η) (ν - μ) ∧ ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.aux_lem_12184 (aux_sym_1389 Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := aux_lem_10987 ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, aux_lem_19003 inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (aux_sym_10.aux_iff_lem_1787.1 ((σ.aux_mem_lem_99 a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, aux_sym_10.aux_iff_lem_1787.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.aux_lem_26785 (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans aux_sym_6691.symm)
  obtain rfl := sub_right_injective (σ.aux_eq_lem_7244 (fun a b _ => r1 a b) a3 aux_sym_5404 c d)
  exact a1.symm.trans aux_sym_8407
theorem aux_sym_8465.eq_of_subring_lem_8 {A : Subring R} (γ : aux_sym_8465 H A) (h : aux_sym_8668 H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.aux_sym_9569 ν u = H.aux_sym_9569 ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.subring_eq_lem_2 a
  exact ⟨_, aux_sym_10.aux_sym_5801 γ.two s1, (of_ring_hom_lem_12 A.subtype s2).aux_sym_9569 b⟩

variable (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R)
include γ δ
theorem aux_sym_8465.aux_decl_255 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (aux_sym_5046 n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.aux_lem_3476 hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.aux_decl_164 δ φ (fun a b => aux_sym_10.aux_sym_6287 (Λ := ⊤) γ.aux_sym_8325 a b trivial) (γ.aux_le_lem_5300 hg).1 g2 (γ.aux_le_lem_5300 hg).2 (γ.aux_le_lem_5300 g1).2 h1
  obtain ⟨e1, e2, aux_sym_7858⟩ := (γ.map φ).aux_eq_lem_4591 (aux_mem_lem_2209 φ γ.two a) (aux_mem_lem_1440 φ b) (aux_mem_lem_2209 φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.mem_of_submonoid_lem_2 φ (fun i p q => hx i (aux_sym_10.aux_sym_3209 q.ne') p) a e1) (ht t b e2))
    (γ.mem_of_submonoid_lem_2 φ (fun i p q => hx i (aux_sym_10.aux_sym_3209 q.ne') p) c aux_sym_7858)
theorem aux_sym_8465.le_of_ring_hom_lem_12 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    aux_sym_2739 H R' Λ ≤ (aux_sym_2739 H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, aux_sym_7098⟩ := γ.subring_eq_lem_2 c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun aux_sym_7098)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).aux_decl_310 ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (aux_sym_6413 φ γ.two s1) b (of_ring_hom_lem_12 φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map aux_sym_10568 (aux_sym_2474 φ sj ht))
theorem aux_sym_8465.local_ring_eq_lem_17 [IsLocalRing R] (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ s ∈ aux_sym_2739 H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ aux_sym_10408 H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).aux_eq_lem_9023 hμ hν (aux_sym_6413 (IsLocalRing.residue R) γ.two hg)
  replace u1 := aux_le_lem_8155 _ γ.two sj u1
  replace v1 := aux_le_lem_8155 _ γ.two sj v1
  replace s1 := γ.le_of_ring_hom_lem_12 δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := γ.aux_lem_3476 (mul_mem (aux_lem_27901 u1) s1.1)
  obtain ⟨v', v2, v3, aux_sym_5719⟩ := γ.aux_lem_3476 (aux_lem_27901 v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', aux_sym_5719, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, aux_sym_9222, one_mul, v3, map_one]

end aux_sym_6671.aux_sym_5566
