module

public import Proofs.Norm.NormExpLog3
public import Proofs.Metric.DistExpLogEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
variable {H : AuxNs3734} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem aux_lem_17895 (A B C : aux_sym_10453 H K) : (A ⊞ B ⊞ C).AuxNs451 (B ⊞ A ⊞ C) :=
  .aux_lem_8390 (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : aux_sym_10453 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (aux_sym_5050 (Fin n) A ⊞ C) (aux_sym_5050 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (AuxNs451.aux_lem_506 (A := aux_sym_5050 (Fin 0) A) (B := aux_sym_5050 (Fin 0) B) (.aux_lem_8390 (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ aux_sym_5050 (Fin n) A ⊞ C) (B ⊞ aux_sym_5050 (Fin n) B ⊞ C) :=
      (((ih.aux_lem_56 A hn hG).aux_lem_19682 (aux_lem_17895 _ _ _) hn hG).trans (h₁.aux_lem_56 _ hc hG) hn).aux_lem_19682
        (aux_lem_17895 _ _ _) hn' hG
    rw [pow_succ]
    refine ((aux_lem_6288 A _ (finSuccEquiv n).injective).aux_lem_506 C).aux_lem_151 ?_ hG
    refine ((option_lem A).aux_lem_506 C).aux_lem_151 ((aux_lem_19440 _ _ _).aux_lem_151 ?_ hG) hG
    refine Le.aux_lem_19682 ?_ ((aux_lem_6288 B _ (finSuccEquiv n).symm.injective).aux_lem_506 C) hn' hG
    exact (step.aux_lem_19682 (aux_lem_29901 _ _ _) hn' hG).aux_lem_19682 ((option_lem_12 B).aux_lem_506 C) hn' hG

variable [Nonempty K] {Y : aux_sym_10453 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem aux_lem_27545 (k₀ : K) (hY : (aux_sym_21 H K).AuxNs451 Y) (hg : Y.ex F h h h ≤ (Y.aux_sym_60 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (aux_sym_2102 R G ^ 2) (aux_sym_21 H K ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) ((Y.aux_sym_60 J ⊞ (aux_sym_283 H k₀ g).aux_sym_3228 K) ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) := by
  have hc : 0 ≤ aux_sym_2102 R G ^ 2 := sq_nonneg _
  have h0 : (Y.auxDef_12847 h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((exp_log_le_lem_114 F hh hh.le).trans (hY.aux_lem_7908 F hh)).trans_eq (ite_eq_left e))
  have aux_sym_6589 : Y.ex F h h h ≤ (Y.aux_sym_60 J ⊞ aux_sym_283 H k₀ g).ex F h h h :=
    hg.trans (aux_lem_10087 F k₀ g hh ▸ aux_le_lem_2339 F (Y.aux_sym_60 J) (aux_sym_283 H k₀ g) hh le_rfl)
  have h1 : Le F h s G (aux_sym_2102 R G ^ 2) (Y.aux_sym_3228 K) ((aux_sym_283 H k₀ g).aux_sym_3228 K ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) :=
    ((of_norm_lem_2 F h0 aux_sym_6589 hG hh hR hd).aux_lem_19682 (aux_lem_3379 _ _) hc hG).aux_lem_19682 (aux_lem_28099 _ _) hc hG
  have h2 := (aux_decl_111 Y J hG).trans (h1.aux_lem_506 (Y.aux_sym_60 J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.aux_lem_506 _).aux_lem_151 ((h2.aux_lem_19682 (aux_lem_28099 _ _) hc hG).aux_lem_19682 (aux_lem_29901 _ _ _) hc hG) hG

theorem aux_sym_8607 (hY : (aux_sym_21 H K).AuxNs451 Y) (hg : Y.ex F h h h ≤ (Y.aux_sym_60 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (aux_sym_2102 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.aux_sym_60 J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.aux_sym_60 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_step_41509 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.le_of_norm_lem_13 hh.le hs hR hd).trans hG
  have key := (aux_lem_27545 (s := s) k₀ hY hg h_step_41509 hh hR hd).iterate (sq_nonneg _) h_step_41509 (n + 1) ((Y.aux_sym_60 J).aux_sym_3228 K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (aux_sym_5050 (Fin (n + 1)) (aux_sym_21 H K)).ex F h s G := by
    rw [exp_log_eq_lem F _ h_step_41509 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (exp_log_le_lem_114 F h_step_41509 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := exp_log_le_lem_87 (K := K) F (Y.aux_sym_60 J) h_step_41509 hs
  have hp := exp_log_le_lem_87 (K := K) F (aux_sym_283 H k₀ g) h_step_41509 hs
  rw [aux_lem_10087 F k₀ g h_step_41509] at hp
  have hX := (aux_le_lem_6428 F (Y.aux_sym_60 J) ((aux_sym_283 H k₀ g).aux_sym_3228 K) h_step_41509 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← exp_log_eq_lem F _ h_step_41509 hh.le, hcard] at hC
  refine low.trans ((((aux_lem_15440 _ _).aux_lem_7908 F h_step_41509).trans ((aux_lem_15440 _ _).aux_lem_7908 F h_step_41509)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (aux_le_lem_6428 F _ _ h_step_41509 hV).trans ((add_le_add (aux_le_lem_6428 F _ _ h_step_41509 hV) le_rfl).trans ?_)
  linarith

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
