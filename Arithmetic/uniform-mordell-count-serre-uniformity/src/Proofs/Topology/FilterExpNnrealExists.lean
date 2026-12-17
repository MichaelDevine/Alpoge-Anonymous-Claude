import Proofs.Topology.ZmodPrimeFilter10

open Filter
open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_5656)
open aux_sym_5167.E.AuxNs6906 (auxDef_12567 AuxNs331 AuxStruct127 auxDef_161)

namespace AuxNs2281

variable [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]

theorem aux_lem_303 (num : AuxNs6906.auxDef_11911) (zero : AuxNs6906.auxDef_3008) (succ : AuxNs6906.auxDef_12816)
    (small : AuxNs6906.auxDef_9060) (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s) (hA : d.aux_decl_646 C) (adm : AuxNs331 n 6 s)
    (h_step_2388 : ∀ p, auxDef_12567 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : aux_sym_1797 → ℤ) (hV : AuxNs2627 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 (ex n j)) :
    ∃ y, IsRat d y (aux_decl_268 s + 1) (s.lam ^ 256) ∧ aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (aux_sym_5656 s 6) (aux_sym_5656 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_13 s adm.ok
  have e : ((s.aux_sym_9989 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : AuxNs413 (𝒮 p).W) (L : AuxNs896 D (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.aux_sym_9989), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h_step_2388 p
  choose D L link using low
  let T : AuxStruct127 6 𝒮 := ⟨D, L, fun p => (aux_lem_16527 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → auxDef_161 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end AuxNs2281

theorem aux_lem_12289 : AuxNs2281 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_step_2388 j hj z hz hz'
  have facts := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 ((aux_sym_5167.aux_sym_2357.aux_sym_166 (n := n) hA (le_refl 10)).and
    ((aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := 10) (by omega)).and ((aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by omega)).and
    ((aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 6 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (by have := adm.exponent; omega)).and
    (aux_sym_5167.aux_sym_2357.eventually_lt_lem_7.and (aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)))))))) s adm.ok
  obtain ⟨aux_sym_6778, aux_sym_1480, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, aux_sym_5952⟩ := facts
  have hL := aux_lem_12322 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.aux_sym_363 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) aux_sym_5952])) (one_le_pow₀ aux_sym_5952)) hbase
  have size : Real.exp z ≤ s.aux_decl_53 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.AuxNs4597 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.aux_sym_363 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.AuxNs4597, Real.exp_log (by linarith)]
      _ ≤ (s.aux_sym_363 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := AuxNs2281.aux_lem_303 num zero succ small 𝒮 hA adm h_step_2388 hj _ (aux_sym_1480 z _ hz hL)
    fun ω => (aux_lem_20220 (by linarith) 0 ω).trans size
  exact aux_sym_6778 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.aux_sym_10068 j hj).eqv, (𝒮 p).T.aux_sym_5971 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end aux_sym_5167.E.AuxNs6720
