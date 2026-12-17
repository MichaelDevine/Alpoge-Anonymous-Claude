import Proofs.NumberField.NumberFieldPolyMatrixEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.NumberField.NumberFieldMatrixDetEq6

namespace AuxNs4304

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix aux_sym_4240 aux_sym_4240.aux_sym_7528

theorem norm_ne_zero_of_ring_hom_prime_lem_3 {I : Type} {p : ℕ} [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) {e : aux_sym_4014 →+* ℂ} {c c' : ℂ}
    {y y' : I → aux_sym_4014} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem ring_hom_prime_iff_lem_2 {n g : ℕ} {y : aux_sym_6119 (Fin g) 8 → aux_sym_4014} : auxDef_9686 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : aux_sym_4014 →+* PadicAlgCl p), n < p → ∀ b : aux_sym_6119 (Fin g) 8, ∃ b', (∃ l, 4 • (aux_sym_283 b' - aux_sym_283 b) = aux_sym_5846 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have aux_sym_3679 (b b' : aux_sym_6119 (Fin g) 8) (t) : aux_sym_6445.up b' = aux_sym_6445.up b + 2 • t ↔ 4 • (aux_sym_283 b' - aux_sym_283 b) = aux_sym_5846 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (aux_sym_3679 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (aux_sym_3679 b c t).2 q⟩, rfl⟩, z, le a⟩

theorem aux_lem_24394 : numberFieldRingHomComplexDef_6 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, aux_sym_6518, hy⟩
  rw [ring_hom_prime_iff_lem_2]
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let j : V (Fin g) →+ AuxStruct232 (aux_sym_3836 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ aux_sym_5201 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := number_field_eq_of_matrix_complex_lem_2 (A := aux_sym_3836 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact aux_iff_lem_303.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (complex_eq_of_matrix_lem_102 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := aux_iff_lem_303.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (complex_eq_of_matrix_lem_102 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, N₀, hj⟩ hε
  have point (c : aux_sym_6119 (Fin g) 8) : aux_sym_152 (aux_sym_9366 c) = aux_sym_283 c := by ext <;> simp [aux_sym_283, aux_sym_152, aux_sym_9366]
  have value (c) : κ * e (y c) = X.c * e (X.θ (aux_sym_9366 c)) := (congrFun hy c).symm.trans (point c ▸ X.aux_sym_5355.aux_sym_5344 (aux_sym_9366 c) :)
  have c₀ : X.c ≠ 0 := (aux_ne_zero_lem_413 X.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have aux_sym_3679 (c c' : aux_sym_6119 (Fin g) 8) : 4 • (aux_sym_9366 c' - aux_sym_9366 c) ∈ aux_sym_1701.AuxStruct291 _ ↔ ∃ l, 4 • (aux_sym_283 c' - aux_sym_283 c) = aux_sym_5846 l := by
    rw [AuxNs4764.aux_iff_lem_1106, show aux_sym_152 (4 • (aux_sym_9366 c' - aux_sym_9366 c)) = 4 • (aux_sym_283 c' - aux_sym_283 c) by ext <;> simp [aux_sym_283, aux_sym_152, aux_sym_9366]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (lt : n < p) :=
      (aux_iff_lem_1325 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : AuxNs79 (AuxNs5077.aux_decl_50 (ι.comp (algebraMap K aux_sym_4014))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(aux_sym_3679 c c').1 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : AuxNs79 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.aux_iff_lem_249 _).1 ((AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (aux_iff_lem_1325 (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(aux_sym_3679 c c').2 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 _ aux_sym_6518 value q.2⟩⟩ γ f m R
      fun d => o ((D.aux_iff_lem_249 _).2 (Int.natCast_dvd_natCast.2 d))

end AuxNs4304
