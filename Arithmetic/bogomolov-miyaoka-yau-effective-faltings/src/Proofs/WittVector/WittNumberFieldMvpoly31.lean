import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.WittVector.WittMvpolyRingHom16

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3)

namespace AuxNs1535

abbrev auxDef_9428 (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem witt_lem_28 (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (AuxStruct4 K (auxDef_9428 ι m)))
    (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_9428 ι m) K y, U] (ev K (auxDef_2553 2 (m + 1)) (auxDef_10120 p K m θ e) Q) =
      ev K (auxDef_2553 2 (m + 1)) ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_9428 ι m) K y ^ e * U] Q := by
  set φ := ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_9428 ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m))
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, aux_sym_3790 p (auxDef_9428 ι m) K y, U] l) :=
    fun l => witt_lem_63 (dep := auxDef_2553 3 (m + 1)) _ l
  have hC : WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  fin_cases l
  · simpa [auxDef_10120, aux_sym_3628.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aux_sym_3790 p (auxDef_9428 ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_9428 ι m))
        (WittVector.map C θ * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0 +
          aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aux_sym_3790 p (auxDef_9428 ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem of_witt_lem_17 (y : ι) (L U : WittVector p (AuxStruct4 K (auxDef_9428 ι m))) {N : ℕ} {s : ℝ}
    {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} (hQ : Q ∈ submoduleDef_121 p K m s) (hs : (N : ℝ) ≤ s) :
    aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N ∣ ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_9428 ι m) K y, U] Q := by
  have hb : aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N = (aux_sym_3790 p (auxDef_9428 ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [aux_sym_2528, aeval_X, pow_mul]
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
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, aux_sym_3790 p (auxDef_9428 ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem witt_exists_lem (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (y : ι)
    (L U : WittVector p (AuxStruct4 K (auxDef_9428 ι m))) (E' : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_9428 ι m))) (N : ℕ)
    (hP : P ∈ wittSubmoduleComapDef p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, primeSumDef_3 p K m P ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_9428 ι m) K y ^ e * U] E' =
      aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
      ∃ R : AuxStruct4 K (auxDef_9428 ι m), ev K (auxDef_2553 2 (m + 1))
        ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_9428 ι m) K y ^ e * U] (D p K I P) =
          aux_sym_2528 p (auxDef_9428 ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (auxDef_10120 p K m θ e) (D p K I P) ∈ submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * aux_sym_377 p 1 I := by
      have : ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := of_witt_lem_17 y L U hQ hN'
    exact ⟨R, by rw [← witt_lem_28, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
    (if hI : I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1) then R I hI else 0) *
      ev K (auxDef_2553 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [primeSumDef_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end AuxNs1535
end aux_sym_5167.Flat.One
