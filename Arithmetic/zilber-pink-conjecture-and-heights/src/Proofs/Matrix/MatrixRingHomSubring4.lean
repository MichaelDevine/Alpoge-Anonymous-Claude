import Proofs.Matrix.MatrixDetLocalRing2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

theorem aux_lem_14385 (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem aux_mem_lem_1745 (hY : g ∈ AuxStruct242 H R (aux_sym_326 Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem aux_mem_lem_227 (a b) : (1 : aux_sym_5046 n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem aux_mem_lem_788 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ aux_sym_326 Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : aux_sym_5046 n R) a b = 0 from ((aux_sym_4018 γ).1 h).2 a b f)]; exact aux_mem_lem_227 a b
theorem aux_mem_lem_1388 {y : aux_sym_3583 n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [aux_sym_6671.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem aux_eq_lem_10227 {R' : Type} [CommRing R'] (φ : R →+* R') (y : aux_sym_3583 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [aux_sym_6671.ad, Matrix.sum_apply]
theorem aux_lem_22058 (k) : aux_sym_92 H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [aux_sym_92]
theorem aux_ne_zero_lem_563 (γ : AuxStruct77 H R) (k) : ∃ z : aux_sym_3583 n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.aux_decl_300 (aux_eq_lem_6703 (Pi.single k 1))
  exact ⟨z, fun i e => γ.aux_decl_429 (S := {0}) (y := z) (hz ▸ aux_mem_lem_1427 _) e, by rw [← hz, aux_lem_22058]⟩
theorem aux_ne_zero_lem_416 (γ' : AuxStruct77 H A) (k) :
    ∃ z : aux_sym_3583 n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, aux_sym_7014, hz⟩ := aux_ne_zero_lem_563 γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (aux_sym_7014 i e), ?_⟩
  rw [← aux_eq_lem_10227, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem AuxNs1249.aux_mem_lem_2115 (γ' : AuxNs1249 H A) (hu : g ∈ aux_sym_10408 H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).toAuxStruct77
  obtain ⟨p, q⟩ := (aux_sym_4018 γ).1 hu
  refine aux_lem_14385 (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact aux_mem_lem_788 γ hu fun z => aux_ne_zero_lem_181 z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := aux_eq_lem_11576 (γ'.sep a b k hk)
  obtain ⟨z, aux_sym_7014, aux_sym_619, hz⟩ := aux_ne_zero_lem_416 γ'.toAuxStruct77 k
  have aux_sym_3129 : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have aux_sym_2778 : ∀ i, H.wt i ∉ aux_sym_326 Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [aux_sym_3129]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [aux_sym_619 s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [aux_sym_3129]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (aux_mem_lem_227 i s)) (aux_sym_7014 s)
    · rw [aux_sym_619 s c, mul_zero]; exact zero_mem _
  have y := aux_mem_lem_1745 (aux_sym_3170 aux_sym_2778) (aux_mem_lem_1388 y2) ih
  rw [sub_mulVec, one_mulVec, aux_sym_6328, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem aux_eq_lem_8977 (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := aux_sym_5469.1 h
  obtain ⟨v, -, rfl⟩ := aux_sym_5469.1 h'
  rw [aux_sym_1641, aux_sym_1641, mul_comm]
theorem AuxNs1249.aux_sym_2562 (γ' : AuxNs1249 H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (aux_sym_2003 H e i i - 1) = δ)
    (hg : g ∈ aux_sym_10408 H Λ ⊤ ν) (hz : g' ∈ aux_sym_10408 H Λ A ν) (f : aux_sym_2003 H e * g = g' * g * aux_sym_2003 H e) : H.aux_sym_9569 ν δ * g * H.aux_sym_9569 (-ν) δ ∈ aux_sym_10408 H Λ A ν := by
  have γ := (γ'.map A.subtype).toAuxStruct77
  obtain ⟨v, v1, v2⟩ := aux_eq_lem_13333 (subring_mem_lem_12 ν δ) hg
  have pi := aux_eq_lem_1721 (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((aux_sym_4018 γ).1 (aux_mem_lem_297 hz)).2
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y ∈ AuxStruct242 H R (aux_sym_326 Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.aux_sym_9569 ν δ * g' = (1 + δ.1 • Y) * H.aux_sym_9569 ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ aux_sym_326 Λ ν 0
      · exact mul_mem (aux_mem_lem_2558 hd (by have := c.2; omega)) (sub_mem (aux_mem_lem_2079 γ'.two (aux_lem_27901 hz) a b) (aux_mem_lem_227 a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [AuxNs4060.aux_sym_9569, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := aux_eq_lem_8977 (subring_mem_lem_12 (H := H) ν δ) (aux_sym_10577 e)
  have k : aux_sym_2003 H e * v = (1 + δ.1 • Y) * v * aux_sym_2003 H e := by
    rw [← mul_one (aux_sym_2003 H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      h_step_28263, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (aux_sym_2003 H e), c, ← mul_assoc, mul_assoc _ (H.aux_sym_9569 ν δ), pi, mul_one]
  refine aux_mem_lem_2619 γ γ'.toAuxStruct77 v1 (γ'.aux_mem_lem_2115 v1 fun a b hb => aux_lem_14385 (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ aux_sym_326 Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (aux_ne_zero_lem_181 s) s.1
    have := aux_sym_6188 k a b
    rw [aux_sym_2003, diagonal_apply_eq] at r2
    rw [aux_sym_2003, diagonal_mul, mul_diagonal, hb, aux_eq_lem_6508, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (aux_mem_lem_1745 aux_sym_2778 y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact aux_mem_lem_788 γ v1 s

theorem aux_lem_26243 : aux_sym_8344 := fun n l H σ => by
  obtain ⟨c, hc⟩ := aux_lem_11270 σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, aux_sym_5336, a3, rfl⟩ := γ'.aux_sym_5282 (aux_sym_6287 σ) hg
  obtain ⟨t', aux_sym_8407, aux_sym_6691⟩ := aux_lem_10361 a2
  obtain ⟨u1, aux_sym_5404, aux_sym_9087⟩ := aux_eq_lem_13333 aux_sym_8407 a1
  obtain ⟨v, aux_sym_7089, aux_sym_4226⟩ := aux_lem_11867 γ aux_sym_5404
  obtain ⟨k', aux_sym_3940, h_step_40029⟩ := aux_lem_3476 γ a3
  obtain ⟨aux_sym_8753, c2, aux_sym_10146⟩ := aux_eq_lem_13333 hη aux_sym_5404
  have e1 : t' * (u * t * aux_sym_5336) = u1 * aux_sym_5336 := by rw [← mul_assoc, ← mul_assoc, aux_sym_9087, mul_assoc u1, mul_eq_one_comm.1 aux_sym_6691, mul_one]
  have e2 : v * aux_sym_8753 * η = aux_sym_5336 * k * k' := by
    rw [mul_assoc, ← aux_sym_10146, ← mul_one u1, ← h_step_40029, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, aux_eq_lem_8977 hη aux_sym_8407, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 aux_sym_4226, one_mul]
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_lem_11867 γ (γ'.aux_mem_lem_2482 (mul_mem aux_sym_7089 c2) hη (e2 ▸ aux_mem_lem_2079 γ'.two (mul_mem (mul_mem a3 hk) aux_sym_3940))).1
  obtain ⟨e, -, rfl⟩ := aux_sym_5469.1 hη
  have p1 := γ'.aux_sym_2562 hd h aux_sym_7089 aux_sym_7014 (by
    rw [← mul_one (z * v * _), ← aux_sym_4226, ← mul_assoc, mul_assoc _ _ u1, aux_sym_10146, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 aux_sym_619, one_mul])
  obtain ⟨v', p2, aux_sym_838⟩ := aux_lem_11867 γ p1
  have pi := aux_eq_lem_1721 (H := H) 1 δ
  have aux_sym_7858 : H.aux_sym_9569 1 δ * t' * (u * t * aux_sym_5336) = v' * H.aux_sym_9569 1 δ * aux_sym_5336 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.aux_sym_9569 1 δ * u1), ← mul_eq_one_comm.1 aux_sym_838, mul_assoc v', mul_assoc _ (H.aux_sym_9569 (-1) δ),
      ← mul_assoc (H.aux_sym_9569 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 aux_sym_4226, mul_one]
  have q : ∀ {A B : aux_sym_5046 n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.aux_sym_9569 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := aux_lem_5108 (aux_lem_5108 (aux_mem_lem_2079 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.aux_sym_9569 ν δ) fun s t => by
      rw [Matrix.smul_apply, AuxNs4060.aux_sym_9569, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact aux_mem_lem_2558 hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (aux_mem_lem_2079 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (subring_mem_lem_12 1 δ) aux_sym_8407, fun i j => ?_⟩
  rw [aux_sym_7858, inv_eq_right_inv (aux_eq_lem_16063 (aux_eq_lem_16063 (mul_eq_one_comm.1 aux_sym_838) pi) h_step_40029), ← mul_assoc k']
  exact ⟨q 1 h1 (aux_lem_27901 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) aux_sym_3940 (aux_lem_27901 p1) i j⟩

end aux_sym_6671.aux_sym_5566.aux_sym_10
