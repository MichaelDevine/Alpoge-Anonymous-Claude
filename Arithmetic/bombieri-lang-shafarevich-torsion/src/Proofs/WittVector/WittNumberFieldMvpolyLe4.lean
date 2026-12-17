module
public import Proofs.WittVector.WittNumberFieldMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

private theorem AuxNs6762.aux_le_lem_3562 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem AuxNs6762.aux_le_lem_1416 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.aux_le_lem_3562 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem aux_sym_6714 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_le_lem_1894 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    submoduleDef_45 p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem aux_le_lem_3350 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') :
    aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_1894 h))

private theorem of_witt_mvpoly_lem_23 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : AuxNs2862 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    AuxNs2862 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_step_8519, h_step_34179, hH⟩ := h
  refine ⟨𝒳, h1.trans (aux_le_lem_1894 hk), h2, fun Q hQ => ?_, H, h_step_8519, h_step_34179,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (aux_le_lem_3350 _ hk) _) (aux_le_lem_1894 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, aux_le_lem_1894 hk hB,
    SetLike.le_def.1 (mul_le_mul' (aux_le_lem_3350 _ hk) (aux_le_lem_1894 hk)) hB'⟩

private theorem of_number_field_mvpoly_lem_17 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : AuxNs6790 den num k ρ J c z τ M) (hk : k ≤ k') (aux_sym_5952 : 0 ≤ J) :
    AuxNs6790 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  aux_sym_3930 := h.aux_sym_3930
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) aux_sym_5952)⟩

private theorem aux_le_lem_4899 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [aux_sym_5167.aux_sym_349.aux_sym_7133]
  linarith

theorem aux_lem_3342 : AuxNs3315 := by
  intro a G G' aux_sym_5024 aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := aux_sym_5024.1
  have hmono := hG.1
  have h_step_3918 := (bound γ α den g hden).1
  have h_step_13391 := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_12634⟩ := aux_sym_4487 n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', h_step_19626, hk'⟩ := h_step_12634 k κ A
  set aux_sym_7356 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ aux_sym_7356 := by
    omega
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') d A A κ E aux_sym_7356 Q r hσ hn hsize
    (aux_sym_6714 hden (by omega)) (fun l => aux_sym_6714 (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.aux_le_lem_1416 g; omega
  have aux_sym_4050 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.aux_le_lem_1416 g
    have h2 := hG.aux_le_lem_1416 (G g)
    omega
  have aux_sym_5044 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.aux_le_lem_3562 _)
    have aux_sym_969 : k ≤ G (G g) := by omega
    have aux_sym_5488 : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul aux_sym_5488 aux_sym_969) aux_sym_4050
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul aux_sym_969 (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.aux_le_lem_1416 (G (G g)); omega)
  have h_step_9849 : E + k' ≤ G (G (G (G (G g)))) := by
    refine h_step_19626.trans (hmono ?_)
    have := hG.aux_le_lem_1416 (G (G (G g)))
    omega
  have h_step_14182 : aux_sym_7356 ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.aux_le_lem_1416 (G (G (G g)))
    have h5 := hG.aux_le_lem_1416 (G (G (G (G g))))
    have aux_sym_10106 := hG.aux_le_lem_1416 (G (G (G (G (G g)))))
    omega
  have aux_sym_7004 : G aux_sym_7356 ≤ G' g := by
    refine (hmono h_step_14182).trans ?_
    refine le_trans ?_ (aux_sym_5024.2 g)
    have h_step_21241 := hG.aux_le_lem_1416 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.aux_le_lem_1416 (G (G (G (G (G (G g))))))
    have h_step_256 := hG.aux_le_lem_1416 (G (G (G (G (G (G (G (G g))))))))
    have aux_sym_1340 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [aux_sym_1340]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G aux_sym_7356 := by positivity
  have h_step_22640 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) aux_sym_7004) h_step_22640.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm aux_sym_9871
  have aux_sym_5952 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((aux_le_lem_4899 F).trans hP.discr)) h_step_22640.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_step_7688 F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (of_number_field_mvpoly_lem_17 hP (le_max_left _ _) aux_sym_5952.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_step_41104 s h_step_33510
    exact of_witt_mvpoly_lem_23 (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (h_step_3918 _ _) (fun l => h_step_13391 l _ _) h_step_33510
      hτ (aux_sym_9871 p (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104 s)) (le_max_right _ _)

end aux_sym_5167.V.AuxNs391
