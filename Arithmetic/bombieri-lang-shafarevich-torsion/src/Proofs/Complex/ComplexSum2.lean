import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4033.aux_sym_7037
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_10384
namespace aux_sym_10036
variable (K : AuxStruct41) (V : complexDef_230) {Γ : AuxStruct232} {J κ : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] [∀ a, aux_decl_845 (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem aux_sym_10991 {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : aux_sym_3583 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : AuxStruct54 Γ k) : aux_sym_3583 Γ fun a j => h a j (k a j) :=
  aux_sym_10083 K fun _ _ m _ hj => (aux_sym_2443 K m hh (aux_sym_2935 K hj (aux_decl_316 K (aux_sym_2382 K m hk :) hj :) :) :)

include V
theorem aux_lem_30253 (t : aux_sym_6522 Γ J) (hb : aux_sym_4937 Γ b) (hc : aux_sym_4937 Γ c) (hN : aux_sym_4937 Γ N) (hY : aux_sym_3583 Γ Y) (hz : aux_sym_3583 Γ z) (hQ : aux_sym_3583 Γ Q) :
    aux_sym_4950 Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := aux_sym_5436 K (aux_sym_7006 K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (aux_sym_9633 K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (aux_sym_4826 K m hb)
      (aux_sym_1632 K m hY :) (aux_sym_2443 K m hQ hj :)).1
  have s2 := eq K (aux_sym_5630 K hN) (aux_sym_10448 K (aux_sym_7006 K hc) (aux_sym_255 K hz hQ))
  exact aux_sym_5420 K s1 s2

theorem complex_sum_le_lem_4 (t : aux_sym_6522 Γ J) (hb : aux_sym_4937 Γ b) (hc : aux_sym_4937 Γ c) (hY : aux_sym_3583 Γ Y) (hz : aux_sym_3583 Γ z) :
    aux_sym_4950 Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  aux_sym_1504 K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => aux_sym_5420 K (aux_sym_10707 K (aux_sym_2745 1) hN :) (aux_sym_1878 K (aux_sym_7006 K (aux_sym_4826 K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (aux_lem_30253 K V (aux_sym_9633 K (aux_decl_406 K m m') t :) (aux_sym_4826 K (aux_decl_406 K m m') hb) (aux_sym_4826 K (aux_decl_406 K m m') hc) (aux_sym_4826 K m' hN) (aux_sym_1632 K (aux_decl_406 K m m') hY :)
          (aux_sym_1632 K (aux_decl_406 K m m') hz :) hQ :))
end aux_sym_10036

theorem aux_lem_1491 : AuxStruct41 → auxDef_11555 → complexDef_230 → complexDef_364 := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine aux_sym_5436 K (aux_sym_4196 K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := aux_sym_7006 K (aux_sym_4826 K m hc)
  have z := aux_sym_10036.aux_sym_10991 K (h := fun e => h (σ e)) (aux_sym_1632 K m hh :) hk
  have z' := aux_sym_10036.aux_sym_10991 K (h := fun e => h' (σ e)) (aux_sym_1632 K m hh' :) hk
  have s := aux_sym_10036.complex_sum_le_lem_4 K V (aux_sym_6838 K (aux_sym_9633 K m t) (aux_sym_6838 K f f)) (aux_sym_4826 K m hb) (aux_sym_4826 K m hc)
    (aux_sym_2737 K (aux_sym_9633 K m t) (aux_sym_1632 K m hy :) (aux_sym_2737 K f z z')) z
  exact s

end aux_sym_4033.aux_sym_7037
