import Proofs.WittVector.WittMvpolyPrime6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (auxDef_10120 wittSubmoduleComapDef)

namespace AuxNs1138

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_lem_28 (θ : WittVector p K) (e : ℕ) (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U] (ev K (auxDef_2553 2 (m + 1)) (auxDef_10120 p K m θ e) Q) =
      ev K (auxDef_2553 2 (m + 1)) ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] Q := by
  set φ := ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, aux_sym_3790 p (auxDef_994 r m) K y, U] l) :=
    fun l => witt_lem_63 (dep := auxDef_2553 3 (m + 1)) _ l
  have hC : WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  fin_cases l
  · simpa [auxDef_10120, aux_sym_3628.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aux_sym_3790 p (auxDef_994 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (WittVector.map C θ * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0 +
          aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem of_witt_lem_41 (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m))) {N : ℕ} {s : ℝ}
    {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} (hQ : Q ∈ submoduleDef_121 p K m s) (hs : (N : ℝ) ≤ s) :
    auxDef_8307 p K r m y ^ N ∣ ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U] Q := by
  have hb : auxDef_8307 p K r m y ^ N = (aux_sym_3790 p (auxDef_994 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [auxDef_8307, aux_sym_2528, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (aux_decl_227 m) := by
    have h : s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (aux_decl_227 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (aux_decl_227 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, aux_sym_3790 p (auxDef_994 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end AuxNs1138

theorem aux_lem_31776 : AuxNs1138 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (auxDef_10120 p K m θ e) (D p K I P) ∈ submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := AuxNs1138.of_witt_lem_41 y L U hQ hN
  exact ⟨R, by rw [← AuxNs1138.witt_lem_28, hR]⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
