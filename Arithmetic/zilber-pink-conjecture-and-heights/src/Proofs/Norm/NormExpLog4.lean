module

public import Proofs.Norm.NormExpLog5
public import Proofs.Metric.DistExpLogEq2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
variable {H : AuxNs3734} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def aux_decl_322 {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem aux_lem_17895 (A B C : aux_sym_10453 H K) : (A ⊞ B ⊞ C).AuxNs451 (B ⊞ A ⊞ C) := by
  refine AuxNs451.aux_lem_8390 aux_decl_322 aux_decl_322 ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : aux_sym_10453 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (aux_sym_5050 (Fin n) A ⊞ C) (aux_sym_5050 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((AuxNs451.aux_lem_8390 (A := aux_sym_5050 (Fin 0) A) (B := aux_sym_5050 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).aux_lem_506 C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.aux_lem_56 A hn hG).aux_lem_19682 (aux_lem_17895 _ _ _) hn hG).trans
      (h₁.aux_lem_56 (aux_sym_5050 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((aux_lem_6288 A e e.injective).aux_lem_506 C).aux_lem_151
      (((option_lem A).aux_lem_506 C).aux_lem_151 ((aux_lem_19440 _ _ _).aux_lem_151 ?_ hG) hG) hG
    exact (((L.aux_lem_19682 (aux_lem_17895 _ _ _) hm hG).aux_lem_19682 (aux_lem_29901 _ _ _) hm hG).aux_lem_19682
      ((option_lem_12 (J := Fin n) B).aux_lem_506 C) hm hG).aux_lem_19682
      ((aux_lem_6288 B e.symm e.symm.injective).aux_lem_506 C) hm hG

variable [Nonempty K] {Y : aux_sym_10453 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem aux_lem_27545 (k₀ : K) (hY : (aux_sym_21 H K).AuxNs451 Y)
    (hg : Y.ex F h h h ≤ (Y.aux_sym_60 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (aux_sym_2102 R G ^ 2) (aux_sym_21 H K ⊞ (Y.aux_sym_60 J).aux_sym_3228 K)
      ((Y.aux_sym_60 J ⊞ (aux_sym_283 H k₀ g).aux_sym_3228 K) ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) := by
  have hP : (Y.auxDef_12847 h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (aux_sym_7379.auxDef_202 a b k₀ H.blank)
    simpa [aux_sym_21, h1] using hT k₀ () k₀ H.blank
  have aux_sym_6589 : Y.ex F h h h ≤ (Y.aux_sym_60 J ⊞ aux_sym_283 H k₀ g).ex F h h h := by
    have := aux_le_lem_2339 F (s := h) (Y.aux_sym_60 J) (aux_sym_283 H k₀ g) hh le_rfl
    rw [aux_lem_10087 F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * aux_sym_2102 R G ^ 2 := by positivity
  rw [← one_mul (aux_sym_2102 R G ^ 2)]
  exact (hY.aux_lem_506 _).aux_lem_151 ((((((aux_decl_111 Y J hG).trans
    ((of_norm_lem_2 F hP aux_sym_6589 hG hh hR hd).aux_lem_506 (Y.aux_sym_60 J) (sq_nonneg _)
    hG) zero_le_one).aux_lem_19682 ((aux_lem_3379 _ _).aux_lem_506 _) hp hG).aux_lem_19682 (aux_lem_28099 _ _) hp
    hG).aux_lem_19682 (aux_lem_17895 _ _ _) hp hG).aux_lem_19682 (aux_lem_28099 _ _) hp hG) hG

theorem aux_sym_8607 (hY : (aux_sym_21 H K).AuxNs451 Y)
    (hg : Y.ex F h h h ≤ (Y.aux_sym_60 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (aux_sym_2102 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.aux_sym_60 J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.aux_sym_60 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_step_41509 : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.le_of_norm_lem_13 hh.le hs hR hd).trans hG
  set D := (Y.aux_sym_60 J).aux_sym_3228 K
  have L := (aux_lem_27545 (s := s) k₀ hY hg h_step_41509 hh hR hd).iterate (sq_nonneg _) h_step_41509 (n + 1) D
  have c0 := exp_log_eq_lem F (aux_sym_21 H K) (J := Fin (n + 1)) (s := s) h_step_41509 hh.le
  set cp := aux_sym_5050 (Fin (n + 1)) (Y.aux_sym_60 J ⊞ (aux_sym_283 H k₀ g).aux_sym_3228 K)
  have c1 := exp_log_eq_lem F (Y.aux_sym_60 J ⊞ (aux_sym_283 H k₀ g).aux_sym_3228 K) (J := Fin (n + 1)) (s := s) h_step_41509 hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have aux_sym_8197 := exp_log_le_lem_87 F (K := K) (aux_sym_283 H k₀ g) h_step_41509 hs
  rw [aux_lem_10087 F k₀ g h_step_41509] at aux_sym_8197
  have aux_sym_7858 := mul_le_mul_of_nonneg_left
    ((aux_le_lem_6428 F (Y.aux_sym_60 J) _ h_step_41509 hV).trans (add_le_add le_rfl aux_sym_8197))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (aux_sym_5050 (Fin (n + 1)) (aux_sym_21 H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (exp_log_le_lem_114 F h_step_41509 (hh.le.trans hs)) (by positivity)
    _ ≤ ((aux_sym_5050 (Fin (n + 1)) (aux_sym_21 H K) ⊞ D) ⊞ D).ex F h s G :=
          ((aux_lem_15440 _ D).aux_lem_7908 F h_step_41509).trans ((aux_lem_15440 _ D).aux_lem_7908 F h_step_41509)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [aux_le_lem_6428 F (cp ⊞ D) D h_step_41509 hV, aux_le_lem_6428 F cp D h_step_41509 hV,
            exp_log_le_lem_87 F (K := K) (Y.aux_sym_60 J) h_step_41509 hs]) (pow_nonneg (sq_nonneg _) _)

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
