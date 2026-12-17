module
public import Proofs.NumberField.NumberFieldMatrixDet42
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq4
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq9
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq14
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixExists2
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe7

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def ringHomAlgHomDef_48 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma eq_of_ring_hom_alg_hom_lem_16 (s : L ≃ₐ[ℚ] L) (a : F →+* L) : ringHomAlgHomDef_48 s a 0 = a := by
  ext x; simp [ringHomAlgHomDef_48]

omit [NumberField F] in
private lemma ring_hom_eq_of_alg_hom_lem_4 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (ringHomAlgHomDef_48 s a n) = ringHomAlgHomDef_48 s a (n + 1) := by
  ext x; simp [ringHomAlgHomDef_48, pow_succ']

private lemma le_of_finrank_ring_hom_lem_4 {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ ringHomAlgHomDef_48 s a m = a := by
  have key : ∀ i j : ℕ, i < j → ringHomAlgHomDef_48 s a i = ringHomAlgHomDef_48 s a j → ringHomAlgHomDef_48 s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [ringHomAlgHomDef_48, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => ringHomAlgHomDef_48 s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma le_of_alg_hom_lem_29 {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma list_prod_lem {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma aux_lem_4447 (τ : ℍ) : aux_sym_9908 1 τ τ := ⟨by simp, by simp⟩

private lemma det_zmod_ne_zero_of_matrix_lem_2 {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem matrix_zmod_le_of_finrank_lem {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_step_21788 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_step_36059 : aux_sym_9908 X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, aux_sym_9908 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : aux_sym_7900 w (6 * p : L) = 0)
    (h_step_26083 : 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ matrixZmodDef_25 (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := ringHomAlgHomDef_48 s a with he
  have e0 : e 0 = a := eq_of_ring_hom_alg_hom_lem_16 s a
  have aux_sym_10632 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => ring_hom_eq_of_alg_hom_lem_4 s a n
  have e1 : e 1 = b := by
    have h := aux_sym_10632 0
    rw [e0, hsab] at h
    exact h.symm
  have h_step_49739 : ∀ i, ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 (f.τ (e i))).lattice, α * ω ∈ (aux_sym_2315 (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => eq_of_ring_hom_complex_lem_31 f hΔ aux_sym_7610 (e i) hα
  have h_step_54397 : ∀ i, ∃ X, aux_sym_9908 X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact h_step_36059⟩
    | succ i ih =>
      have h := ring_hom_exists_of_alg_hom_lem_2 f hΔ s _ _ ih
      rwa [aux_sym_10632, aux_sym_10632] at h
  choose G hG h_step_7408 using fun i => eq_of_complex_lem_865 (h_step_49739 i) (h_step_54397 i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have aux_sym_5944 : ∀ i, aux_sym_9908 (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, aux_sym_9908 X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨h_step_36059, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, h_step_7408 i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := det_le_of_matrix_finrank_lem hB f hΔ aux_sym_7610 hd (e i) (e (i + 1)) (aux_sym_5944 i).1 (aux_sym_5944 i).2
    refine det_zmod_ne_zero_of_matrix_lem_2 (aux_sym_5944 i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => det_ne_zero_of_ring_hom_alg_hom_lem f s (e i)
  have h_step_28110 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (aux_sym_5944 (i + 1)).1
    have h2 := (aux_sym_5944 (i + 1)).2
    rw [← aux_sym_10632, ← aux_sym_10632] at h1 h2
    obtain ⟨k, hk⟩ := zmod_exists_of_matrix_ring_hom_lem f hΔ hj hj' hp s (e i) (e (i + 1)) (aux_sym_5944 i).1 h2
    exact ⟨k, hk⟩
  choose k hk using h_step_28110
  obtain ⟨m, hm1, h_step_23904, hem⟩ := le_of_finrank_ring_hom_lem_4 hd s a
  refine ⟨m, hm1, h_step_23904, ?_⟩
  have h_step_49203 : ∀ n, aux_sym_9908 (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using aux_lem_4447 (f.τ (e 0))
    | succ n ih =>
      rw [list_prod_lem Z n]
      exact aux_lem_3749 ih (aux_sym_5944 n).1
  have aux_sym_8200 : matrixZmodDef_25 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := h_step_49203 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := eq_of_matrix_complex_lem_28 (h_step_49739 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have aux_sym_5060 : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [aux_sym_5060, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, h_step_52392⟩ := ih
      obtain ⟨δ, hδ, h_step_21803⟩ := ring_hom_zmod_eq_of_alg_hom_lem_2 f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', h_step_21803, list_prod_lem T n, h_step_52392, mul_smul_comm, smul_smul]
        rfl
  have hP : matrixZmodDef_25 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, h_step_52392⟩ := hS m hm1
    have h_step_39974 := of_ring_hom_alg_hom_lem_15 f hp w (s ^ m) a hem hw h_step_26083 (le_of_alg_hom_lem_29 hs m)
    rw [h_step_52392, smul_pow] at h_step_39974
    rcases hε with rfl | rfl
    · simpa using h_step_39974
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using h_step_39974
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := matrix_of_det_zmod_lem m T Y (fun i => (k i : ZMod p)) hT hY hrel aux_sym_8200 hP
  simpa [Y, Z, T, e0] using this

end AuxNs3019.AuxNs273
