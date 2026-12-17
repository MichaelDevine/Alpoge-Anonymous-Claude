module
public import Proofs.NumberField.NumberFieldPlaceMvpoly55

public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem aux_sym_2633 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem aux_le_lem_3448 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

private theorem aux_sym_7548 {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem ideal_of_mvpoly_lem_5 {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : mvpolyAevalDef_105 S x) : aux_sym_5167.aux_sym_3096.mvpolyIdealAevalDef_10 (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem aux_lem_24456 : auxDef_9593 := by
  classical
  intro _ G G' hL proj aux_sym_7565 diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ aux_sym_5952 aux_sym_6647 hh hγ hM
  have hG := hL.1
  have aux_sym_8526 : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (aux_sym_2633 hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le aux_sym_8526 n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have h_step_24792 : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (aux_sym_2633 hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ h_step_24792
    (fun q hq ↦ aux_sym_6714 (hle 1) (hS q hq)) (aux_sym_413 _) aux_sym_6647 (by simp)
  obtain ⟨𝒟, hsize, h_step_11490⟩ := aux_sym_7565 ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := aux_le_lem_3448 F
  have h_step_35628 : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans aux_sym_5952
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have h_step_5457 : mvpolyPrimeCoeffDef_10 (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : aux_sym_3628 p ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)),
        wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E y → ∃ z : aux_sym_3628 p (ι ⊕ ι') (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
          aux_sym_5167.aux_sym_3096.mvpolyIdealAevalDef_10 (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have h_step_12033 : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := h_step_11490.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y ⟨h_step_11490.inside _ y hy.1 hE, h_step_12033⟩
      exact ⟨z, ideal_of_mvpoly_lem_5 hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, h_step_14665, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ submoduleDef_45 p (fun _ : ι ↦ 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 g →
        Q ∈ submoduleDef_45 p (fun _ : ι ↦ 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (G (G (G g))) :=
      fun _ hQ ↦ aux_sym_6919.2 fun a ha ↦ (aux_sym_6919.1 hQ a ha).trans hg3
    refine ⟨P, R, h_step_14665, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans aux_sym_5952)
    (fun q hq ↦ (aux_sym_7548 x q).1 (h_step_11490.zero q hq))
    (fun h ↦ h_step_11490.ne_zero ((aux_sym_7548 x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ h_step_5457
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ h_step_35628)
  gcongr

end aux_sym_5167.aux_sym_3096.aux_sym_7037
