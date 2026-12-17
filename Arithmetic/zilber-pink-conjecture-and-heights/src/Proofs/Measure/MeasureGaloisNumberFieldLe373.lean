module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodNnreal38

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_le_lem_1816 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem aux_eq_lem_7692 (w : AuxNs1686 L) (P : Nat.Primes) (m : ℕ) (x : 𝓞 L) :
    aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) m (w.aux_sym_3555 P (m + 1) x) = w.aux_sym_3555 P m x := by
  unfold AuxNs1686.aux_sym_3555
  split_ifs with hP
  · exact w.fld_290 P hP m x
  · simp [aux_sym_4249.aux_sym_1256.aux_sym_27]

private theorem aux_eq_lem_11618 (w : AuxNs1686 L) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) (x : 𝓞 L) :
    aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (w.aux_sym_3555 P n x) = w.aux_sym_3555 P j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  induction k with
  | zero =>
    show aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (w.aux_sym_3555 P j x) = _
    rw [zmod_eq_lem_170 (P := P) (Nat.le_refl j)]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j))) (RingHom.id _)) _
  | succ k ih =>
    have e1 : aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (w.aux_sym_3555 P (j + k + 1) x) =
        aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) (j + k) (w.aux_sym_3555 P (j + k + 1) x)) := by
      rw [zmod_eq_lem_170 (P := P) (by omega : j ≤ j + k + 1), zmod_eq_lem_170 (P := P) (by omega : j ≤ j + k),
        zmod_eq_lem_170 (P := P) (by omega : j + k ≤ j + k + 1)]
      exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j)))
        ((ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j ≤ j + k)) (ZMod ((P : ℕ) ^ j))).comp
          (ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j + k ≤ j + k + 1)) (ZMod ((P : ℕ) ^ (j + k)))))) _
    show aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (w.aux_sym_3555 P (j + k + 1) x) = _
    rw [e1, aux_eq_lem_7692, ih]

private theorem le_of_zmod_lem_34 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ} {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V : aux_sym_1797 → 𝓞 L} (h : aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (V o)) ≤ τ) (h' : aux_sym_297 (fun o => E' o ≠ w.aux_sym_3555 P n (V o)) ≤ τ') :
    aux_sym_297 (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.aux_sym_3555 P n (V o)} ∪ {o | E' o ≠ w.aux_sym_3555 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc aux_sym_297 (fun o => E o ≠ E' o) = aux_sym_7730.real {o | E o ≠ E' o} := rfl
    _ ≤ aux_sym_7730.real ({o | E o ≠ w.aux_sym_3555 P n (V o)} ∪ {o | E' o ≠ w.aux_sym_3555 P n (V o)}) := measureReal_mono hsub
    _ ≤ aux_sym_7730.real {o | E o ≠ w.aux_sym_3555 P n (V o)} + aux_sym_7730.real {o | E' o ≠ w.aux_sym_3555 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h h'

theorem AuxNs1686.AuxNs1163.aux_sym_27 {w : AuxNs1686 L} {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : σ → aux_sym_1797 → 𝓞 L} (h : w.AuxNs1163 P n t E V) :
    w.AuxNs1163 P j t (fun α o => aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (E α o)) V := by
  refine ⟨aux_lem_6633 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine aux_le_lem_1816 fun o hA hB => hA ?_
  show aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (E α o) = w.aux_sym_3555 P j (V α o)
  rw [hB]; exact aux_eq_lem_11618 w P hjn _

theorem AuxNs1686.AuxNs3528.of_nnreal_lem_2 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) {V : σ → aux_sym_1797 → 𝓞 L} {B e : ℝ}
    (h : w.AuxNs3528 ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → aux_sym_1797 → 𝓞 L) :
    w.AuxNs3528 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold AuxNs1686.AuxNs3528 AuxNs1686.AuxNs524 at h ⊢
  obtain ⟨y, f, hy, aux_sym_706, aux_sym_6822, hf⟩ := h
  refine ⟨y, f, hy, aux_sym_706, aux_sym_6822, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have hsa : ∀ x, AuxNs5949 n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact aux_lem_26925 n
  have h0 : w.aux_sym_345.aux_decl_413 P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β))
      (fun β => E (Sum.inr β)) = 0 :=
    w.aux_sym_345.nnreal_eq_zero_of_zmod_lem P h7 (aux_lem_2270 Sum.inr_injective hE.1)
  rw [w.aux_sym_345.eq_of_zmod_nnreal_lem_35 P h7 hsa hE.1, h0, aux_sym_4274]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨aux_lem_2270 Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem AuxNs1686.AuxNs3528.of_nnreal_sum_lem_2 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : AuxNs2219 ω S n a) (hb : AuxNs2219 ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.aux_sym_6029 (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → aux_sym_1797 → 𝓞 L} {B e : ℝ}
    (h : w.AuxNs3528 ω S n a V B e) : w.AuxNs3528 ω S n b V B (e + r) := by
  unfold AuxNs1686.AuxNs3528 AuxNs1686.AuxNs524 at h ⊢
  obtain ⟨y, f, hy, aux_sym_706, aux_sym_6822, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (aux_sym_706 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.aux_sym_7409, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have hd := w.aux_sym_345.dist_sum_eq_lem_10 P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.aux_sym_345.aux_decl_413 P n (a P) E) (w.aux_sym_345.aux_decl_413 P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.aux_sym_345.aux_decl_413 P n (a P) E) (y := w.aux_sym_345.aux_decl_413 P n (b P) E)]
    calc dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (b P) E)
        ≤ dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E) +
          dist (w.aux_sym_345.aux_decl_413 P n (a P) E) (w.aux_sym_345.aux_decl_413 P n (b P) E) := dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem AuxNs1686.AuxNs3528.aux_decl_132 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S j a) {V : σ → aux_sym_1797 → 𝓞 L} {B e : ℝ}
    (h : w.AuxNs3528 ω S j a V B e) : w.AuxNs3528 ω S n a V B e := by
  unfold AuxNs1686.AuxNs3528 AuxNs1686.AuxNs524 at h ⊢
  obtain ⟨y, f, hy, aux_sym_706, aux_sym_6822, hf⟩ := h
  refine ⟨y, f, hy, aux_sym_706, aux_sym_6822, fun P hP E hE => ?_⟩
  rw [w.aux_sym_345.eq_of_zmod_nnreal_lem_76 P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.aux_sym_27 hjn)

theorem AuxNs1686.AuxNs3528.aux_decl_171 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) (hst : AuxNs2219 ω S j a)
    {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e) : w.AuxNs3528 ω S j a V B (e + 1 / S) := by
  unfold AuxNs1686.AuxNs3528 AuxNs1686.AuxNs524 at h ⊢
  obtain ⟨y, f, hy, aux_sym_706, aux_sym_6822, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_step_38964 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_53117 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_step_54327 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (aux_sym_706 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.aux_sym_7409, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_step_38524, H, hH⟩ := htP P hP
    have h_step_47210 := hH.aux_sym_27 (j := j) hjn
    have h_step_47097 := hst.1 P hP
    have h1 : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P j (a P) (fun α o => aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w.aux_sym_345.eq_of_zmod_nnreal_lem_76 P hjn h_step_47097.1 hH.1]
      exact hf P hP H hH
    have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
    have hτ1 : aux_sym_358 S ≤ S⁻¹ := by unfold aux_sym_358; exact pow_le_of_le_one h_step_53117 h_step_38964 (by norm_num)
    have h_step_660 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_step_2478 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) h_step_660) h_step_38524
    have aux_sym_8036 : ∀ α, aux_sym_297 (fun o => aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (H α o) ≠ E α o) ≤ aux_sym_358 S + aux_sym_358 S := fun α =>
      le_of_zmod_lem_34 (h_step_47210.2 α) (hE.2 α)
    have h2 := w.aux_sym_345.dist_log_le_of_zmod_lem P h_step_47097.1 h_step_47097.2 h_step_47210.1 hE.1 (by linarith) (by linarith) aux_sym_8036
    have h_step_18868 : 0 ≤ aux_sym_406 (aux_sym_358 S + aux_sym_358 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := aux_le_lem_2922 hS (by linarith) (by linarith : aux_sym_358 S + aux_sym_358 S ≤ 5 * aux_sym_358 S)
      (mul_nonneg (Nat.cast_nonneg _) h_step_660) h_step_2478
    have h4 : 4 * S * (Fintype.card σ : ℝ) * aux_sym_406 (aux_sym_358 S + aux_sym_358 S) (j * Real.log P) ≤
        4 * S * S * aux_sym_406 (aux_sym_358 S + aux_sym_358 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_step_18868
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_step_53117 h_step_38964 (by norm_num)
    calc dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P j (a P) E)
        ≤ dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P j (a P) (fun α o => aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (H α o))) +
          dist (w.aux_sym_345.aux_decl_413 P j (a P) (fun α o => aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j (H α o))) (w.aux_sym_345.aux_decl_413 P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end aux_sym_9833.Field.AuxNs305
