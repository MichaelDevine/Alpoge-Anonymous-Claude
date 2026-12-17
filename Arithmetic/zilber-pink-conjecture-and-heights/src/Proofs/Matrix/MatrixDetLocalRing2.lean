import Proofs.Matrix.MatrixSubring
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

open IsLocalRing
variable (H Λ R) in
def subringDef_10 : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ aux_sym_10408 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (aux_sym_1389 Λ ν) (⊤ : Subring R), g = u * m * u'
theorem subring_lem {c : ℕ} (h : IsUnit (c.factorial : R)) : AuxNs149 c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem aux_lem_14268 {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem aux_le_lem_10185 (aux_sym_7269 : auxDef_10264) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → AuxNs1249 H R ∧ ∀ Λ, subringDef_10 H R Λ := by
  obtain ⟨c1, h1⟩ := aux_lem_11270 σ
  obtain ⟨c2, -, h2⟩ := aux_sym_7269 n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (subring_lem (aux_lem_14268 (by omega) u)) ν g ⟨?_, aux_lem_5962 γ.toAuxStruct77 hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := aux_lem_3476 γ.toAuxStruct77 hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem aux_sym_10551 [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem aux_eq_zero_lem_571 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((aux_sym_4018 γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem aux_mem_lem_297 (h : g ∈ aux_sym_10408 H Λ A ν) : g ∈ aux_sym_10408 H Λ ⊤ ν :=
  aux_lem_13099 (P := (· ∈ aux_sym_10408 H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => aux_mem_lem_2095 b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem aux_iff_lem_1787 {v} : v ∈ aux_sym_1389 Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem aux_mem_lem_1370 (r : aux_sym_7723 H Λ ν) (h : g ∈ G H (aux_sym_1389 Λ ν) A) : g ∈ T H A :=
  aux_lem_28196 (Λ := aux_sym_1389 Λ ν) (P := (· ∈ T H A)) (fun u a => aux_sym_5469.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (aux_iff_lem_1787.1 b).1 (aux_iff_lem_1787.1 b).2).elim) (fun _ _ => mul_mem) h
theorem AuxNs1249.eq_of_local_ring_lem_5 [IsLocalRing R] (γ : AuxNs1249 H R) (aux_sym_7269 : subringDef_10 H R Λ) (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ s ∈ aux_sym_3053 H Λ ⊤, ∃ v ∈ aux_sym_10408 H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ aux_sym_10408 H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨aux_sym_2778, y2⟩, rfl⟩ := γ.aux_eq_lem_8754 hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ aux_sym_10408 H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (aux_mem_lem_2281 p q trivial) hy.1, by
      rw [map_mul, aux_sym_1708 _ γ.two]
      refine r.elim (fun r => mul_mem (aux_mem_lem_2095 q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, aux_eq_lem_213, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := aux_lem_3476 γ.toAuxStruct77 aux_sym_2778
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := aux_sym_7269 ν y aux_sym_2778 (aux_sym_10551 e fun a b f => (residue_eq_zero_iff _).1
    (aux_eq_zero_lem_571 (γ.map (residue R)).toAuxStruct77 y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, aux_mem_lem_1370 hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : aux_sym_5046 n A}
include h2
theorem aux_mem_lem_1301 (h : M ∈ aux_sym_10408 H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ aux_sym_10408 H Λ A ν := (subring_eq_lem_3 A h2 _).le ⟨M, h, rfl⟩
theorem aux_sym_5801 (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (aux_eq_lem_7060 A h2 _).le ⟨M, h, rfl⟩
theorem aux_mem_lem_2724 (h : M ∈ aux_sym_3053 H Λ ⊤) : A.subtype.mapMatrix M ∈ aux_sym_3053 H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨aux_sym_5801 h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem aux_lem_1765 (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (aux_eq_lem_7060 A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : AuxNs1249 H A) (aux_sym_7269 : subringDef_10 H A Λ)
include γ aux_sym_7269
theorem AuxNs1249.aux_eq_lem_307 (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ aux_sym_10408 H Λ A μ, ∃ s ∈ aux_sym_3053 H Λ A, ∃ v ∈ aux_sym_10408 H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ aux_sym_10408 H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := aux_lem_1765 γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, aux_sym_6438, v', aux_sym_6135, rfl⟩ := γ.eq_of_local_ring_lem_5 aux_sym_7269 hμ hν a
  exact ⟨_, aux_mem_lem_1301 γ.two a1, _, aux_mem_lem_2724 γ.two a2, _, aux_mem_lem_1301 γ.two a3, A.subtype.mapMatrix t, (subring_eq_lem A).le ⟨t, aux_sym_6438, rfl⟩, _,
    aux_mem_lem_1301 γ.two aux_sym_6135, by simp only [map_mul]⟩
theorem AuxNs1249.aux_sym_187 (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ aux_sym_10408 H Λ A (-ν), ∃ m ∈ G H (aux_sym_1389 Λ ν) A, ∃ u' ∈ aux_sym_10408 H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := aux_lem_1765 γ.two hg
  obtain ⟨M', -, e⟩ := aux_lem_3476 γ.toAuxStruct77 a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := aux_sym_7269 ν M a (aux_sym_10551 e fun a b f z => let ⟨r, r1, r2⟩ := aux_eq_lem_11576 z; h a b f r r1 r2)
  exact ⟨_, aux_mem_lem_1301 γ.two v1, _, aux_sym_5801 γ.two t1, _, aux_mem_lem_1301 γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem aux_mem_lem_2558 (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem aux_iff_lem_1909 (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (aux_mem_lem_2558 h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), aux_mem_lem_2558 h⟩
theorem aux_eq_lem_1721 (ν) (ϖ : Rˣ) : H.aux_sym_9569 ν ϖ * H.aux_sym_9569 (-ν) ϖ = 1 := by rw [aux_lem_19528, add_neg_cancel]; simp [AuxNs4060.aux_sym_9569]
theorem subring_mem_lem_12 (ν) (ϖ : Rˣ) : H.aux_sym_9569 ν ϖ ∈ T H (⊤ : Subring R) := aux_eq_lem_8453 (H := H) ν ϖ ▸ aux_sym_10577 _
theorem aux_sym_87.aux_sym_9569 {w : auxDef_3015 l} (h : aux_sym_87 H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 μ ϖ * g := Matrix.ext fun a b => by
  rw [AuxNs4060.aux_sym_9569, AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem aux_eq_lem_6796 (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 ν ϖ * g := Matrix.ext fun a b => by
  rw [AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [aux_mem_lem_1235 h a b f, zero_mul, mul_zero]
theorem aux_decl_343 (w : auxDef_3015 l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def aux_sym_491 (a b : aux_sym_5046 n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : aux_sym_5046 n R}
theorem aux_sym_491.rfl : aux_sym_491 H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem aux_sym_491.aux_lem_439 (h : a = b) : aux_sym_491 H Λ A a b := h ▸ .rfl
theorem aux_sym_491.trans (h : aux_sym_491 H Λ A a b) (h' : aux_sym_491 H Λ A b c) : aux_sym_491 H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem aux_sym_491.symm (h : aux_sym_491 H Λ A a b) (γ : AuxStruct77 H R) : aux_sym_491 H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := aux_lem_3476 γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem aux_sym_491.mul (h : aux_sym_491 H Λ A a b) (c : aux_sym_5046 n R) : aux_sym_491 H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem aux_decl_979 (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    aux_sym_491 H Λ A (g * H.aux_sym_9569 ν ϖ) (H.aux_sym_9569 ν ϖ) := by
  obtain ⟨y, aux_sym_2778, y2⟩ := eq_of_submonoid_lem_2 (g := H.aux_sym_9569 (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, aux_mem_lem_2281 p (k i p q).1 (mul_mem (aux_mem_lem_2558 h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), aux_eq_lem_6558 _ _ i s⟩) hg
  exact ⟨y, aux_sym_2778, by rw [← one_mul g, ← aux_eq_lem_1721 (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_1721 ν ϖ), mul_one]⟩
theorem aux_lem_15306 (hg : g ∈ T H A) : aux_sym_491 H Λ A (g * H.aux_sym_9569 ν ϖ) (H.aux_sym_9569 ν ϖ) := ⟨g, aux_lem_7219 hg, (aux_lem_4425 hg).aux_sym_9569 (fun _ => _root_.rfl) ϖ⟩
theorem AuxNs1249.aux_mem_lem_1192 (γ : AuxNs1249 H A) (c : AuxNs1361 H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, aux_sym_87 H (aux_sym_8801 _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := aux_sym_8482 γ.toAuxStruct77 hm
  obtain ⟨r, r1, r2⟩ := aux_eq_lem_11576 up
  have aux_sym_1252 : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, aux_lem_12128 (γ.map A.subtype).toAuxStruct77 c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -aux_sym_1252)⟩

end aux_sym_6671.aux_sym_5566.aux_sym_10
