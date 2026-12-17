import Proofs.General.AuxLemmas1378
import Proofs.Measure.MeasureMatrixDet9
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureFilterDistEqZero2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs2052
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem aux_sym_216 (h_step_15965 : zmodDef_13) (h_step_19752 : zmodDef_196) (h_step_30048 : auxDef_9610) (hCA : AuxNs5300)
    {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (h_step_10441 : 2 * k + 8 ≤ S.pmin)
    (hint : aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_step_23749 : ∀ (g : aux_sym_4202) E, zmodDef_125 ((P : ℕ) ^ n) (auxDef_1178 g Z) E p →
        dist (A.auxDef_6224 P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (h_step_23599 : dist (A.auxDef_6224 P (F.aux_sym_347 s)) (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P
        (fun v => algHomZmodDef_7 (N v : ZMod P))
        (fun v => A.auxDef_6224 P (F.E.z v)) (algHomZmodDef_7 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : zmodDef_125 ((P : ℕ) ^ n) Z E (p - π')) :
    let aux_sym_991 := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := aux_sym_2804 (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := aux_sym_127 n S.κ (fun j => a (α, j)) - aux_sym_127 n S.κ (fun j => a (γ, j)) + S.fld_1686 k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ aux_sym_6129 (A.auxDef_6224 P (F.aux_sym_347 s)) (S.ζ P aux_sym_991 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.auxDef_6224 P (F.aux_sym_347 s)) (S.ζ P aux_sym_991 a) ≤ δ / k + √(2 * μ / k) ∧
      aux_sym_2804 (A.auxDef_6224 P (F.aux_sym_347 s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.auxDef_6224 P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := h_step_15965 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := h_step_19752 ((P : ℕ) ^ n) _ (auxDef_1178 (F.g v) Z) _ (p - π') π' h1 (h_step_30048 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := h_step_23749 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.aux_sym_5829 v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.fld_1686 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.auxDef_6224 P (F.E.z v)) (A.auxDef_6224 P (F.aux_sym_347 s))
    (S.aux_sym_9699 P hP) (S.aux_sym_3044 P hP α γ a k hαγ hint h_step_10441) hn hαγ hk hE.1 hinj hnd hu h_step_23599

theorem aux_sym_6528 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem aux_lem_27204 : auxDef_4694 := by
  intro hV hW hR _ _ _ _ hCA h_step_47733
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, -, -, h_step_15965, h_step_55526, -,
      h_step_30048, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, h_step_51258, -, h_step_16036, -⟩ := hW
  obtain ⟨-, -, -, -, -, h_step_9703, -, -, -, h_step_6670, -, -, h_step_24505, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_step_46249 _ hrep hint hk aux_sym_6094 h_step_1921 hT
  obtain ⟨h_step_10441, h_step_1207⟩ := aux_sym_6094
  intro δ μ m'
  have h1 := h_step_24505 S Z (fun P E => S.ζ P E a) y e p m hrep (h_step_6670 S a).1 h_step_46249
  have h2 := h_step_47733 F S s T h_step_1921 h_step_1207 hT
  obtain ⟨B, hB, h_step_52168⟩ := h_step_51258 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_step_55255 E' h_step_42058 => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨h_step_23749, hnd, hinj, -, h_step_23599⟩ := h_step_52168 P hP h_step_55255
    obtain ⟨E, hE, rfl⟩ := h_step_55526 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (aux_sym_6528 P n s.2 hnd) h_step_42058
    have hc := aux_sym_216 h_step_15965 h_step_19752 h_step_30048 hCA F S s a e p P hP hn hαγ hk h_step_10441 hint h_step_23749 hnd hinj
        h_step_23599 E hE
    dsimp only at hc
    show dist (A.auxDef_6224 P ((k : ℝ≥0)⁻¹ • F.aux_sym_347 s)) _ ≤ _
    rw [aux_sym_279.eq_of_nnreal_lem_449]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨h_step_23749, hnd, hinj, -, h_step_23599⟩, E, hE⟩ :=
      h_step_16036 S _ _ (h_step_51258 S _ _ _ _ ⟨B, hB', h_step_52168⟩ hF) hcard
    have hc := aux_sym_216 h_step_15965 h_step_19752 h_step_30048 hCA F S s a e p P hP hn hαγ hk h_step_10441 hint h_step_23749 hnd hinj
        h_step_23599 E hE
    dsimp only at hc
    obtain ⟨c1, -, aux_sym_10146⟩ := hc
    have h_step_47734 := (h_step_15965 _ Z E (p - π') α γ s.2 s.1 hE hαγ (aux_sym_6528 P n s.2 hnd)).1
    obtain ⟨aux_sym_991, h_step_41668⟩ : ∃ aux_sym_991, aux_sym_991 = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← h_step_41668] at h_step_47734 c1
    have hr : aux_sym_2804 (S.ζ P E a) = aux_sym_1573 S a 0 := (h_step_9703 S P E a a hP hE.1).2.1
    have hrs := (h_step_9703 S P _ a a hP h_step_47734).2.1
    have h_step_47938 := (S.aux_sym_9699 P hP).mean _ a h_step_47734
    have hip := aux_sym_6440.aux_eq_lem_6867 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.auxDef_6224 P (F.aux_sym_347 s))
        (S.ζ P aux_sym_991 a)
    rw [h_step_47938, mul_zero, sub_zero] at hip
    have e2 : aux_sym_2804 (A.auxDef_6224 P (F.aux_sym_347 s)).aux_sym_2728 = aux_sym_2804 (F.aux_sym_347 s).aux_sym_2728 := by
      rw [← aux_sym_1256.Lift.aux_eq_lem_12875, aux_sym_279.aux_eq_lem_7953]
    rw [hr] at c1 aux_sym_10146
    refine ⟨c1.trans ?_, (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (aux_sym_6440.aux_le_lem_2853 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (aux_sym_6881 _)
    · rw [← aux_sym_279.aux_eq_lem_7953 P (F.aux_sym_347 s)]
      exact aux_sym_10146

end aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs2052
