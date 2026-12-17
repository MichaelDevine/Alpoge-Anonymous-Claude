import Proofs.Matrix.MatrixTraceLinearMap7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

theorem aux_lem_22869 {M : aux_sym_5046 n A} (h : aux_sym_10576 H.L (A.subtype.mapMatrix M)) : aux_sym_10576 H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := aux_sym_6188 (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, aux_sym_6671.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem aux_mem_lem_2619 (γ : AuxStruct77 H R) (γ' : AuxStruct77 H A) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ aux_sym_10408 H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : aux_sym_5046 n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (aux_sym_4018 γ).1 h
  refine (subring_eq_lem_3 A γ'.two _).le ⟨M, (aux_sym_4018 γ').2 ⟨aux_lem_22869 h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem aux_eq_lem_5813 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [aux_sym_1158] using aux_sym_6188 (aux_eq_lem_11783 γ h (H.wt a)) a a
theorem aux_lem_5108 (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem AuxNs1249.aux_mem_lem_2482 (γ' : AuxNs1249 H A) {u t : aux_sym_5046 n R} (hu : u ∈ aux_sym_10408 H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ aux_sym_10408 H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := aux_sym_5469.1 ht
  have h1 : aux_sym_2003 H v ∈ T H A := γ.tor (aux_lem_24200 v) (aux_eq_lem_13438 v) (aux_mem_lem_1043 (Set.mem_singleton _) _) fun i => by
    simpa [aux_sym_2003, aux_eq_lem_5813 γ.toAuxStruct77 hu] using e i i
  obtain ⟨t', t1, t2⟩ := aux_lem_10361 h1
  refine ⟨aux_mem_lem_2619 γ.toAuxStruct77 γ'.toAuxStruct77 hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact aux_lem_5108 e (aux_mem_lem_2079 γ'.two (aux_lem_7219 (Λ := Λ) t1)) a b
theorem aux_eq_lem_11576 {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : AuxNs1249 H O.toSubring) {g : aux_sym_5046 n K}
include γ'
theorem AuxNs1249.aux_sym_159 (hi : H.wt i ≠ 0) (aux_sym_5336 : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, AuxNs1361 H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.aux_sym_9569 ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have aux_sym_5436 : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := aux_ne_zero_lem_1050 e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.aux_sym_3150 i j hi e
  obtain ⟨r, r1, r2⟩ := aux_eq_lem_11576 hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) aux_sym_5436)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.aux_sym_62 γ.toAuxStruct77 (IsUnit.of_mul_eq_one r r2) a.1 b a aux_sym_6691
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (aux_mem_lem_2281 hi aux_sym_5336 (one_mem _)) (aux_mem_lem_2281 hj (aux_mem_lem_1490 e aux_sym_5336) (neg_mem aux_sym_8407)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, aux_eq_lem_8999 γ.toAuxStruct77 hj, mul_one]
theorem AuxNs1249.aux_sym_5282 (hμ : aux_sym_7723 H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := AuxNs334 γ.toAuxStruct77 γ.aux_sym_8325 (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = aux_sym_2003 H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [aux_eq_lem_4341, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, aux_sym_1641]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, aux_sym_10577 t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi aux_sym_5336 e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, aux_eq_lem_10068]
  generalize (aux_sym_78 t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (aux_mem_lem_2281 hi aux_sym_5336 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [aux_eq_lem_213, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', aux_sym_5555, f⟩ := γ'.aux_sym_159 hi aux_sym_5336 e a ha
  refine ⟨aux_sym_78 t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem aux_sym_5555 hk, rfl⟩, ?_⟩
  rw [← aux_sym_1641, mul_assoc (aux_sym_2003 H t) (aux_sym_2003 H _), ← mul_assoc (x H j _), ← aux_eq_lem_16210, f, aux_eq_lem_8453]
  simp only [mul_assoc]
theorem AuxNs1249.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.aux_sym_5282 (aux_sym_6287 γ'.aux_sym_8325) hg
  obtain ⟨k', aux_sym_5336, aux_sym_5555⟩ := aux_lem_3476 (γ'.map O.toSubring.subtype).toAuxStruct77 d
  obtain ⟨p, q⟩ := γ'.aux_mem_lem_2482 a b fun s r => by
    rw [← mul_one (u * t), ← aux_sym_5555, ← mul_assoc]
    exact aux_lem_5108 h (aux_mem_lem_2079 γ'.two aux_sym_5336) s r
  exact mul_mem (mul_mem (aux_lem_27901 p) (aux_lem_7219 q)) d
end

theorem aux_lem_24700 : subringDef_31 := fun n l H σ => by
  obtain ⟨c, hc⟩ := aux_lem_11270 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.aux_sym_303
  exact ⟨γ'.int hg, γ'.aux_sym_5282 (aux_sym_6287 σ) hg⟩

end aux_sym_6671.aux_sym_5566.aux_sym_10
