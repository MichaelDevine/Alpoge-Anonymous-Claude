import Proofs.MvPolynomial.MvpolyComplexComputable4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs2988
open MvPolynomial
def aux_sym_9748 (φ : AuxStruct153) : AuxStruct153 := .aux_sym_9758 id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem aux_iff_lem_979 (K : Type) [Field K] (φ : AuxStruct153) (n : ℕ) (e e' : ℕ → K) : (aux_sym_9748 φ).aux_sym_305 K n (aux_sym_3428 e e') ↔ φ.aux_sym_305 K n e' := by
  show φ.aux_sym_305 K n (fun i => aux_sym_3428 e e' (2 * i + 1)) ↔ _
  rw [show (fun i => aux_sym_3428 e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [aux_sym_3428, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def aux_sym_2926 (φ : AuxStruct153) : AuxStruct153 := .not (.ex (aux_sym_9748 (.all (.not φ))))
theorem aux_iff_lem_775 (K : Type) [Field K] (φ : AuxStruct153) (k W : ℕ) (e : ℕ → K) : (aux_sym_2926 φ).aux_sym_305 K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.aux_sym_305 K (Nat.pair k w) e' := by
  show (¬ ∃ e', (aux_sym_9748 (.all (.not φ))).aux_sym_305 K _ (aux_sym_3428 e e')) ↔ _
  simp only [aux_iff_lem_979]
  simp [AuxStruct153.aux_sym_305]
theorem aux_sym_983 (aux_sym_8398 : aux_sym_8461) (φ : AuxStruct153) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.aux_sym_305 K n 0 ↔ φ.aux_sym_305 ℂ n 0 := by
  obtain ⟨T, h⟩ := aux_sym_8398 φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem aux_lem_17028 (j : ℕ) : aux_sym_225 (AuxNs1903.aux_sym_5737 aux_sym_10005) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem aux_lem_31752 : auxDef_9513 := by
  rintro aux_sym_9763 aux_sym_8398 aux_sym_1588 rep aux_sym_4696 abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (aux_sym_10005 s) := fun s => by cases s <;> infer_instance
  let aux_sym_8494 : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (aux_sym_2926 φ).aux_sym_305 ℂ (Nat.pair k W) 0
  have aux_sym_8043 := AuxNs1903.aux_sym_2464.hd (aux_sym_10005 := aux_sym_10005) [.n, .n] .n
  have aux_sym_1948 := (AuxNs1903.aux_sym_2464.hd (aux_sym_10005 := aux_sym_10005) [.n] .n).aux_sym_4070 .n
  have aux_sym_4382 := ((AuxNs1903.aux_sym_2464.hd (aux_sym_10005 := aux_sym_10005) [] .n).aux_sym_4070 .n).aux_sym_4070 .n
  have F := ((AuxNs1903.aux_sym_4950.aux_sym_1168 aux_sym_8494 aux_sym_4382 aux_sym_1948).and ((AuxNs1903.aux_sym_4950.aux_sym_1168 (· < ·) aux_sym_8043 aux_sym_1948).and (AuxNs1903.aux_sym_4950.aux_sym_1168 ((aux_sym_2926 φ).aux_sym_305 ℂ) (AuxNs1903.aux_sym_2464.ap (c := .n) Nat.pair aux_sym_4382 aux_sym_8043) (AuxNs1903.aux_sym_2464.aux_sym_1771 _ .e 0)))).not.all.all.all
  have E : AuxNs1903.aux_sym_9184 fun M : aux_sym_6412 => ∀ x B W, ¬ (M.aux_sym_1168 (a := .n) (b := .n) aux_sym_8494 x B ∧ M.aux_sym_1168 (a := .n) (b := .n) (· < ·) W B ∧
      M.aux_sym_1168 (a := .n) (b := .e) ((aux_sym_2926 φ).aux_sym_305 ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.aux_sym_1771 (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := aux_sym_9763 aux_sym_8519 aux_sym_10005 .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) aux_sym_8494 (((E.aux_decl_400 (rep.1 _ Primrec₂.natPair)).aux_decl_400 (aux_sym_4696.aux_decl_400 (abs (aux_sym_2926 φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, aux_sym_1480, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := aux_sym_1588 (aux_sym_9748 φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (aux_iff_lem_979 ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (aux_sym_225 M k) B (aux_sym_225 M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K aux_sym_1480, aux_iff_lem_775, ← aux_iff_lem_775 _ φ k _ 0, aux_sym_983 aux_sym_8398, aux_iff_lem_775]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (aux_iff_lem_979 ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (aux_lem_17028 j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (aux_sym_8494 · (G k + 1)) (aux_lem_17028 k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := (aux_iff_lem_775 ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 aux_sym_2416⟩
end aux_sym_4970.AuxNs2988
