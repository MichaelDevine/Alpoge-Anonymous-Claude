import Proofs.Polynomial.PolyPrimeLt

noncomputable section
namespace aux_sym_5167.AuxNs4750
open aux_sym_5167.D hiding AuxNs838 aux_sym_10453 aux_sym_5336 aux_sym_6867 polyPrimeDef_8 polyPrimeDef_11 AuxNs506 polyPrimeDef polyPrimeEvalDef_2 polyPrimeDef_2
open Polynomial

section
variable {K : Type} [Field K]

private theorem aux_sym_4573 (u : K[X][X]) (n : ℕ) : (aux_decl_179 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [aux_decl_179, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem eq_of_poly_lem_206 (u v : K[X][X]) : aux_decl_179 (u + v) = aux_decl_179 u + aux_decl_179 v :=
  Polynomial.ext fun n => by simp only [aux_sym_4573, coeff_add, derivative_add]

private theorem eq_of_poly_lem_193 (u v : K[X][X]) : aux_decl_179 (u - v) = aux_decl_179 u - aux_decl_179 v :=
  Polynomial.ext fun n => by simp only [aux_sym_4573, coeff_sub, derivative_sub]

private theorem eq_of_poly_lem_79 (u v : K[X][X]) : aux_decl_179 (u * v) = aux_decl_179 u * v + u * aux_decl_179 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, aux_sym_4573, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem eq_of_poly_lem_98 (G u v : K[X][X]) : aux_decl_271 G (u + v) = aux_decl_271 G u + aux_decl_271 G v := by
  simp only [aux_decl_271, eq_of_poly_lem_206, derivative_add]; ring

private theorem aux_eq_lem_8103 (G u v : K[X][X]) : aux_decl_271 G (u - v) = aux_decl_271 G u - aux_decl_271 G v := by
  simp only [aux_decl_271, eq_of_poly_lem_193, derivative_sub]; ring

private theorem eq_of_poly_lem_93 (G u v : K[X][X]) : aux_decl_271 G (u * v) = aux_decl_271 G u * v + u * aux_decl_271 G v := by
  simp only [aux_decl_271, eq_of_poly_lem_79, derivative_mul]; ring

private theorem eq_zero_of_poly_lem_29 (G : K[X][X]) : aux_decl_271 G G = 0 := by
  simp only [aux_decl_271]; ring

private theorem poly_eq_lem_48 (G u : K[X][X]) (n : ℕ) :
    aux_decl_271 G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * aux_decl_271 G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, eq_of_poly_lem_93, ih]; push_cast; ring

private theorem eq_zero_of_poly_prime_lem (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : aux_decl_271 G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, poly_eq_lem_48, hp, zero_mul, zero_mul]

private theorem of_poly_lem_290 {G x : K[X][X]} (h : G ∣ x) : G ∣ aux_decl_271 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [eq_of_poly_lem_93, eq_zero_of_poly_lem_29, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem aux_lem_11281 : polyPrimeDef_8 := by
  intro K _ p _ _ a N G b c Δ h
  have h_step_12434 : aux_decl_271 G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact eq_zero_of_poly_prime_lem p G _
  have aux_sym_6233 : aux_decl_271 G (b ^ p) = 0 := eq_zero_of_poly_prime_lem p G b
  have hgp : aux_decl_271 G (aux_decl_179 G ^ p) = 0 := eq_zero_of_poly_prime_lem p G (aux_decl_179 G)
  have hc : aux_decl_271 G c = derivative G * aux_decl_179 G ^ p * aux_sym_5862 p - aux_decl_179 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [aux_decl_271, h.cs, h.aux_sym_1771]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs aux_sym_626 R R' ⟨hA, hB⟩
    constructor
    · have h1 := of_poly_lem_290 hA
      have e1 : aux_decl_271 G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * aux_decl_271 G q - b ^ p * (aux_decl_271 G c * qs + c * aux_decl_271 G qs) - aux_decl_271 G R := by
        simp only [aux_eq_lem_8103, eq_of_poly_lem_93, h_step_12434, aux_sym_6233]; ring
      have key : C (Δ ^ p) * (aux_decl_271 G q - derivative G * aux_sym_5862 p * aux_sym_626 + aux_decl_179 G * X ^ (p - 1) * qs) -
          b ^ p * c * aux_decl_271 G qs - (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') =
          aux_decl_271 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * aux_sym_5862 p * (C (Δ ^ p) * aux_sym_626 - b ^ p * aux_decl_179 G ^ p * qs - R') +
            aux_decl_179 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := of_poly_lem_290 hB
      have e2 : aux_decl_271 G (C (Δ ^ p) * aux_sym_626 - b ^ p * aux_decl_179 G ^ p * qs - R') =
          C (Δ ^ p) * aux_decl_271 G aux_sym_626 - b ^ p * aux_decl_179 G ^ p * aux_decl_271 G qs - aux_decl_271 G R' := by
        simp only [aux_eq_lem_8103, eq_of_poly_lem_93, h_step_12434, aux_sym_6233, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs aux_sym_626 R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs aux_sym_626 R R' q₂ h_step_42025 h_step_31175 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end aux_sym_5167.AuxNs4750
