import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.Matrix.MatrixComplexFinset9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H.G
open aux_sym_6671 aux_sym_6671.H aux_sym_6671.aux_sym_4730 Matrix aux_sym_4729.K
open aux_sym_9078.aux_sym_6091 (aux_sym_5701)
variable {s : Sc} {i j n : ℕ} {D : AuxStruct54}
def aux_sym_2678 (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, aux_sym_2733 s c j ∧ P c
def auxDef_2381 (D : AuxStruct54) := AuxNs4961.aux_sym_2926 fun h : auxDef_3040 => h D
def auxDef_12065 (D : AuxStruct54) := AuxNs4961.aux_sym_2926 fun h : linIndepDef_5 => h D
def auxDef_10006 (D : AuxStruct54) := AuxNs4961.aux_sym_2926 fun h : H.auxDef_9569 => h D
def auxDef_7448 (D : AuxStruct54) := AuxNs4961.aux_sym_2926 fun h : aux_sym_4364 => h D
def auxDef_7814 (D : AuxStruct54) := AuxNs4961.aux_sym_2926 fun h : auxDef_11669 => h D
def auxDef_10835 (n : ℕ) := AuxNs4961.aux_sym_2926 fun h : aux_sym_9078.aux_sym_6091.submoduleLinIndepSumDef => h (Fin n × Fin n)
theorem aux_sym_2030 (s : Sc) (K : ℝ) (a k : ℕ) [h : aux_sym_2733 s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    aux_sym_2678 s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, aux_decl_80 e k⟩
structure Z (s : Sc) (D : AuxStruct54) : Prop extends aux_sym_1382 D s.R where
  aux_sym_6806 : aux_sym_5701 s.R (aux_sym_9261 D.L ℝ) ∧ aux_sym_5701 s.R (aux_sym_9261 D.L ℝ)⁻¹
  aux_sym_5653 : aux_sym_5701 s.R (aux_sym_9261 D.L ℂ) ∧ aux_sym_5701 s.R (aux_sym_9261 D.L ℂ)⁻¹
  w : aux_sym_5701 s.R (aux_sym_7674 ((aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).adjugate))
  dt : aux_sym_2733 s (aux_sym_9261 D.L ℤ).det.natAbs 0
theorem Z.aux_sym_6 (z : Z s D) : aux_sym_2733 s D.n 0 := ⟨z.sz.1⟩
theorem aux_sym_9222 {a b c : ℕ} (p : a ≤ s.aux_sym_326 j) (q : b ≤ s.aux_sym_326 j) (r : c ≤ s.aux_sym_326 j) : a + (b + c) ≤ s.aux_sym_326 (j + 1) :=
  le_trans (by omega) (aux_sym_5 s (3 * s.aux_sym_326 j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → aux_sym_5046 n K}
variable (s w m) in
def AuxNs4484 (j : ℕ) (M : X → aux_sym_5046 n K) : Prop := aux_sym_7279 w m (s.aux_sym_326 j) M
theorem AuxNs4484.up (h : AuxNs4484 s w m i M) (j : ℕ) (l : i ≤ j := by omega) : AuxNs4484 s w m j M := aux_sym_7279.up h (s.up l)
theorem AuxNs4484.aux_sym_73 [aux_sym_2733 s n 0] (h : AuxNs4484 s w 1 i M) (k : AuxNs4484 s w m j M') : AuxNs4484 s w m (max i j + 1) fun x => M x * M' x :=
  (aux_sym_7279.aux_sym_73 h k).up (aux_sym_9222 (aux_sym_5 s n _) s.up s.up)
theorem AuxNs4484.r [aux_sym_2733 s n 0] (h : AuxNs4484 s w m i M) (k : AuxNs4484 s w 1 j M') : AuxNs4484 s w m (max i j + 1) fun x => M x * M' x :=
  (aux_sym_7279.r h k).up (aux_sym_9222 (aux_sym_5 s n _) s.up s.up)
theorem AuxNs4484.add (h : AuxNs4484 s w m i M) (k : AuxNs4484 s w m j M') : AuxNs4484 s w m (max i j + 1) fun x => M x + M' x :=
  (aux_sym_7279.add h k).up (aux_sym_9222 (aux_sym_5 s 2 _) s.up s.up)
theorem AuxNs4484.aux_sym_60 (h : AuxNs4484 s w m i M) (k : AuxNs4484 s w m j M') : AuxNs4484 s w m (max i j + 1) fun x => M x - M' x :=
  (aux_sym_7279.aux_sym_60 h k).up (aux_sym_9222 (aux_sym_5 s 2 _) s.up s.up)
theorem AuxNs4484.aux_sym_191 (h : AuxNs4484 s w m i M) : AuxNs4484 s w m i fun x => -M x := aux_sym_7279.aux_sym_191 h
theorem AuxNs4484.aux_sym_79 (h : AuxNs4484 s w m i M) : AuxNs4484 s w m i fun x => (M x)ᵀ := aux_sym_7279.aux_sym_79 h
theorem AuxNs4484.smul (h : AuxNs4484 s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : AuxNs4484 s w m (i + 1) fun x => r • M x :=
  (aux_sym_7279.smul r e h).up (aux_sym_5 s _ _)
theorem AuxNs4484.const {C : aux_sym_5046 n K} (h : aux_sym_5701 s.R C) : AuxNs4484 s w 1 0 fun _ => C := aux_sym_7279.const h
theorem AuxNs4484.aux_sym_62 : AuxNs4484 s w 1 0 fun _ => (1 : aux_sym_5046 n K) := aux_sym_7279.aux_sym_62.up (Nat.zero_le _)
theorem AuxNs4484.aux_sym_353 (h : ∀ x B, w x B → aux_sym_5701 B (M x)) : AuxNs4484 s w 1 0 M := (aux_sym_7279.aux_sym_353 h).up (aux_sym_5 s 1 _)
theorem AuxNs4484.wt (h : ∀ x B, w x B → aux_sym_5701 (m x) (M x)) : AuxNs4484 s w m 0 M := (aux_sym_7279.wt h).up (Nat.zero_le _)
theorem AuxNs4484.aux_decl_76 (z : Z s D) {v : X → aux_sym_3583 D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    AuxNs4484 s w 1 3 fun x => ad D.L K (v x) :=
  have := z.aux_sym_6
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (aux_sym_5 s 1 0)
  (aux_sym_7279.aux_decl_76 z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (aux_sym_5 s (D.n * (s.aux_sym_326 0 * s.aux_sym_326 0) + 1) 3)
end
end aux_sym_4729.H.G
