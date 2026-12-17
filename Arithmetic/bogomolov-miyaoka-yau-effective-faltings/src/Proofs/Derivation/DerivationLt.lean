import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3875

variable {B : Type}

theorem aux_lt_lem_439 {m k : ℕ} (x : Fin m → B) (v : Fin k → B) (i : Fin (m + k)) :
    Fin.append x v i = if h : (i : ℕ) < m then x ⟨i, h⟩ else v ⟨i - m, by omega⟩ := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem aux_eq_lem_13315 {m k : ℕ} (x : Fin m → B) (v : Fin k → B) (j : Fin (k + m)) :
    Fin.append x v (finAddFlip j) = Fin.append v x j := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · simp [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

variable {A : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem eq_of_derivation_lem_142 (hM : AuxNs3020) {δ : Derivation A B B} {n : ℕ} {x : Fin (n + 1) → B}
    (hx : derivationAevalDef_5 x δ) : ∀ (k : ℕ) (v : Fin k → B) (N : ℕ) (h : N + 1 = (n + 1) + k),
      derivationAevalDef_5 (fun i : Fin (N + 1) => Fin.append x v (i.cast h)) δ := by
  intro k
  induction k with
  | zero =>
    intro v N h
    obtain rfl : N = n := by omega
    convert hx using 1
    funext i
    simp only [aux_lt_lem_439]
    split_ifs with h'
    · rfl
    · exact absurd i.isLt (by simp at h'; omega)
  | succ k ih =>
    intro v N h
    obtain rfl : N = (n + k) + 1 := by omega
    have hz := hM A B δ (n + k) _ (v (Fin.last k)) (ih (Fin.init v) (n + k) (by omega))
    convert hz using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, aux_lt_lem_439]
      split_ifs with h'
      · simp at h'
        omega
      · congr 1
        ext
        simp
    · rw [Fin.snoc_castSucc, aux_lt_lem_439, aux_lt_lem_439]
      split_ifs with h' h'' h''
      · rfl
      · simp at h' h''
        omega
      · simp at h' h''
        omega
      · simp only [Fin.init]
        congr 1

end AuxNs3875

theorem AuxNs3875 : auxDef_6391 := by
  intro _ aux_sym_5952 hS hM hP A B _ _ _
  refine ⟨fun n P => aux_sym_5952 A B n P, ?_⟩
  rintro δ δ' ⟨n, P, hP1⟩ ⟨m, Q, h_step_8187⟩
  have hx : derivationAevalDef_5 P.val δ := ⟨P, rfl, hP1⟩
  have hy : derivationAevalDef_5 Q.val δ' := ⟨Q, rfl, h_step_8187⟩
  have h1 : n + m + 1 + 1 = (n + 1) + (m + 1) := by omega
  have h2 : n + m + 1 + 1 = (m + 1) + (n + 1) := by omega
  have hz := AuxNs3875.eq_of_derivation_lem_142 hM hx (m + 1) Q.val (n + m + 1) h1
  have hw := AuxNs3875.eq_of_derivation_lem_142 hM hy (n + 1) P.val (n + m + 1) h2
  let e : Equiv.Perm (Fin (n + m + 1 + 1)) :=
    (finCongr h2).trans (finAddFlip.trans (finCongr h1.symm))
  have he : (fun i : Fin (n + m + 1 + 1) => Fin.append P.val Q.val (i.cast h1)) ∘ e =
      fun i => Fin.append Q.val P.val (i.cast h2) := by
    funext i
    simp only [Function.comp_apply, e, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self]
    exact AuxNs3875.aux_eq_lem_13315 _ _ _
  rcases hP A B δ _ _ e hz with h | h
  · rw [he] at h
    exact hS A B δ δ' _ _ h hw
  · rw [he] at h
    obtain ⟨a, ha⟩ := hS A B (-δ) δ' _ _ h hw
    exact ⟨-a, by rw [ha, smul_neg, neg_smul]⟩

end aux_sym_5167.AuxNs2369.AuxNs409
