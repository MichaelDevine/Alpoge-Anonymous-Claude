module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1730
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228

private theorem aux_sym_6714 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : aux_sym_388 g P) :
    aux_sym_388 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : aux_sym_9536 g y x) : aux_sym_9536 h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hgh hb, hz⟩

theorem aux_sym_6756 (E : AuxNs1828) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.AuxStruct302 g w) :
    E.AuxStruct302 h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => aux_sym_10705 hgh (hw.2.2 l)⟩

theorem aux_lem_32273 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : AuxStruct13 K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : auxDef_12161 e y z) : auxDef_12161 e' y z :=
  fun f hf => hz f (aux_sym_10705 hee hf)

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact aux_sym_5016 hG _

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    aux_sym_9536 n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem aux_lem_7738 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs2804 G) (E : AuxNs1828) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.AuxStruct302 g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.AuxStruct302 (G^[4] g) (fun i => a i * c) ∧ aux_sym_9536 (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => aux_le_lem_5421 hG (Nat.zero_le n) g
  have h_step_34820 : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have aux_sym_4939 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have aux_sym_969 : aux_sym_9536 (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (aux_lem_19447 E.y aux_sym_4939) (aux_lem_19447 E.y aux_sym_4939)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact h_step_34820.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, aux_sym_9536 (G^[n] g) E.y (a i) := fun n i => aux_sym_10705 (hle n) (ha.2.2 i)
  have h_step_35470 : aux_sym_9536 (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k aux_sym_969 aux_sym_969).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have h_step_54076 : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [h_step_54076]
    have aux_sym_4030 : G^[3] g ≤ G^[4] g := aux_le_lem_5421           hG (by norm_num) g
    have h_step_43846 : G^[2] g ≤ G^[4] g := aux_le_lem_5421           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => aux_sym_10705            aux_sym_4030
      ((hL E (G^[2] g) (a i) k (hai 2 i) aux_sym_969).2.1 : aux_sym_9536 (G^[3] g) E.y (a i * k))⟩, aux_sym_10705 h_step_43846 aux_sym_969⟩
  · have h_step_54076 : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [h_step_54076]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) h_step_35470).2.1⟩,
      aux_sym_10705 (aux_le_lem_5421 hG (i := 3) (j := 4)                       (by norm_num) g) h_step_35470⟩

end aux_sym_5167.AuxNs416.AuxNs1730
