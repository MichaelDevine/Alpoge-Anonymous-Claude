import Proofs.Matrix.MatrixDetExp3
import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.Matrix.MatrixDetLe2
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix18
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_4729.Y
theorem aux_sym_9592 {R R' : ℕ} {z : ℂ} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem aux_lem_16441 {n R R' : ℕ} {L : MatrixSumStruct n} (h : aux_sym_270 L R) (l : R ≤ R') : aux_sym_270 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class aux_sym_703 extends Sc where
  aux_sym_2446 : ∀ {D : AuxStruct54} {C : D.AuxNs171} {s K N}, AuxNs6498.DerivationMatrixDetStruct C s K N → AuxStruct232
  aux_sym_3501 : AuxStruct54 → AuxStruct232
  lc : aux_sym_10109 → AuxStruct54 → AuxStruct232
  aux_sym_8942 : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ aux_sym_1701 R ((S.C D).ζ 3)
instance : AuxNs302 ℂ := ⟨fun z => ⟨(aux_sym_1701 · z), aux_sym_9592⟩⟩
instance (n : ℕ) : AuxNs302 (MatrixSumStruct n) := ⟨fun L => ⟨aux_sym_270 L, aux_lem_16441⟩⟩
instance (D : AuxStruct54) : AuxNs302 D.AuxNs171 := ⟨fun C => aux_sym_10453 (C.r 3)⟩
instance : AuxNs302 (IntermediateField ℚ ℂ) := ⟨fun E => .aux_decl_157 fun R => ∃ ζ, aux_sym_1701 R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : AuxNs302 (aux_sym_7836.AuxNs4060 n l) := ⟨fun H => aux_sym_10453 H.L⟩
instance : AuxNs302 AuxNs6498.AuxNs38 := ⟨fun s => aux_sym_10453 s.L⟩
instance : AuxNs302 AuxStruct242 := ⟨fun s => aux_sym_10453 s.s⟩
variable [aux_sym_703] {S : AuxStruct232} {i j k R : ℕ}
instance : AuxNs302 AuxStruct54 := ⟨fun D => (AuxStruct232.aux_decl_157 (aux_sym_2788 D)).aux_decl_400 (aux_sym_703.aux_sym_3501 D)⟩
instance {D : AuxStruct54} (C : D.AuxNs171) (s K N) : AuxNs302 (AuxNs6498.DerivationMatrixDetStruct C s K N) := ⟨aux_sym_703.aux_sym_2446⟩
instance {D : AuxStruct54} (C : D.AuxNs171) : AuxNs302 (AuxStruct292 D C) := ⟨fun g => (aux_sym_10453 g.toAuxStruct242).aux_decl_400 ((aux_sym_10453 g.H₀).aux_decl_400 ((aux_sym_10453 g.P₀).aux_decl_400 ((aux_sym_10453 g.N₀).aux_decl_400
  (.all fun a : g.𝒢 => aux_sym_10453 a.1))))⟩
def aux_sym_9593 (S : aux_sym_10109) (D : AuxStruct54) : AuxStruct232 := aux_sym_703.lc S D

theorem aux_le_lem_4822 (k R : ℕ) : A k R ≤ aux_sym_8743 k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem aux_lem_17084 (R : ℕ) : aux_sym_6058 (aux_sym_8743 2 R) := (aux_sym_5701.aux_lem_283 (S := .top) (a := 65536)).le R trivial
theorem aux_sym_4136 (j R : ℕ) : A j (aux_sym_8743 2 R) ≤ aux_sym_8743 (j + 2) R := (aux_le_lem_4822 j _).trans (aux_eq_lem_5506 j 2 R).ge
theorem aux_lem_9920 {T U : AuxStruct232} (j : ℕ) (h : ∀ R, aux_sym_6058 R → T.p R → U.p (A j R)) [x : aux_sym_5701 S T i] : aux_sym_5701 S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (aux_lem_17084 _) (T.mono (x.le R s) (aux_le_lem_2368 2 _))) ((aux_sym_4136 j _).trans (aux_eq_lem_5506 (j + 2) i R).ge)⟩
theorem aux_sym_68 {β : Type} {F : β → AuxStruct232} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : aux_sym_2678 S k F P :=
  .aux_decl_157 o fun R s => (h _ (aux_lem_17084 R) (S.mono s (aux_le_lem_2368 2 R))).imp fun c h => ⟨(F c).mono h.1 ((aux_sym_4136 j R).trans (aux_lem_29977 Le.le le_rfl)), h.2⟩
theorem aux_lem_2540 {β γ : Type} {F : β → AuxStruct232} {G : γ → AuxStruct232} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    aux_sym_2678 S k F fun c => aux_sym_2678 S k G (P c) := by
  obtain ⟨c, a, b⟩ := (aux_sym_68 (S := S) (k := k) (F := fun x : β × γ => (F x.1).aux_decl_400 (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem aux_exists_lem_457 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : aux_sym_5566.Sc R H.L → 99 ≤ R → ∃ c ≤ aux_sym_5566.aux_sym_6157 R j, P c) (b : aux_sym_6058 R)
    (s : ((aux_sym_10453 n).aux_decl_400 ((aux_sym_10453 l).aux_decl_400 (aux_sym_10453 H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (aux_sym_10453 c).p (A 1 R) ∧ P c :=
  (h s.2.2 (aux_sym_5566.aux_le_lem_8616 b)).imp fun _ h => ⟨h.1.trans (aux_sym_5566.aux_le_lem_7395 b (e.trans_le (aux_sym_5566.aux_le_lem_8616 b))), h.2⟩
theorem aux_lem_24470 : AuxStruct114 (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem aux_sym_3681 {X : Prop} {P} {e : X = aux_sym_5566.AuxNs366 P} (o : X) (h : aux_sym_5566.aux_sym_10849 (A 9) X e) [Le 11 k] (n l : ℕ) (H : aux_sym_7836.AuxNs4060 n l) (σ : aux_sym_5566.Std H) :
    aux_sym_2678 ((aux_sym_10453 n).aux_decl_400 ((aux_sym_10453 l).aux_decl_400 ((aux_sym_10453 H).aux_decl_400 S))) k aux_sym_10453 fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  aux_sym_68 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem aux_le_lem_8529 {α : Type} {T : α → AuxStruct232} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, aux_sym_2678 (T a) j aux_sym_10453 (P a))
    (b : ∀ a ∈ s, aux_sym_5701 S (T a) i) : aux_sym_2678 S (Nat.add j i) aux_sym_10453 fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (aux_sym_5701.aux_decl_256 (U := T a) (i := j) (T := aux_sym_10453 (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).aux_lem_214⟩
theorem aux_decl_470 {α : Type} [AuxNs302 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, aux_sym_5701 S (aux_sym_10453 a) i)
    [h : ∀ a, aux_sym_5701 (S.aux_decl_400 (aux_sym_10453 a)) (aux_sym_10453 (c a)) j] : aux_sym_2678 S (Nat.add j i) aux_sym_10453 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (aux_le_lem_2368 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (aux_eq_lem_5506 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem aux_sym_1440 {β γ : Type} {F : β → AuxStruct232} {G : γ → AuxStruct232} {P : β → γ → Prop} (h : aux_sym_2678 S k F fun c => aux_sym_2678 S k G (P c)) :
    ∃ c, aux_sym_6738 S (F c) k ∧ ∃ d, aux_sym_6738 S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [aux_sym_5701 S (aux_sym_10453 (Fintype.card α + 1)) i] : aux_sym_5701 S (aux_sym_10453 (Fintype.card (Option α))) i :=
  .aux_sym_9211 (T := aux_sym_10453 (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : MatrixSumStruct n} [aux_sym_5701 S (aux_sym_10453 L) i]
instance : aux_sym_5701 S (aux_sym_10453 L.c) i := .aux_sym_9211 (T := aux_sym_10453 L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : aux_sym_5701 S (aux_sym_10453 (aux_sym_9261 L ℤ).det) (Nat.add (Nat.add 1 2) i) := aux_lem_9920 (T := aux_sym_10453 L) 1 fun _ b h =>
  ((aux_sym_5566.det_lem_48 (aux_sym_5566.aux_le_lem_8616 b) h.1 (aux_sym_5566.Sc.aux_sym_9261 h)).aux_sym_8248 (k := 2) (aux_sym_5566.aux_le_lem_8616 b) (by nlinarith [aux_sym_5566.aux_le_lem_8616 b])).trans
    (aux_sym_5566.aux_le_lem_7395 b ((by decide : 2 < 99).trans_le (aux_sym_5566.aux_le_lem_8616 b)))
end
section
variable {D : AuxStruct54} [aux_sym_5701 S (aux_sym_10453 D) i]
instance : aux_sym_5701 S (aux_sym_10453 D.L) i := .aux_sym_9211 (T := aux_sym_10453 D) fun _ ⟨⟨_, l, h⟩, _⟩ => aux_lem_16441 h.2.1 l
instance : aux_sym_5701 S (aux_sym_10453 D.n) i := .aux_sym_9211 (T := aux_sym_10453 D.L) fun _ h => h.1
end
instance {D : AuxStruct54} {C : D.AuxNs171} [x : aux_sym_5701 S (aux_sym_10453 C) i] : aux_sym_5701 S (aux_sym_10453 (C.r 3)) i := x
instance {Z : aux_sym_10109} {D : AuxStruct54} [aux_sym_5701 S (aux_sym_9593 Z D) i] : aux_sym_5701 S (aux_sym_10453 (Z.C D)) i := .aux_sym_9211 (T := aux_sym_9593 Z D) fun _ h => (aux_sym_703.aux_sym_8942 _ _ _ h).1
instance {Z : aux_sym_10109} {D : AuxStruct54} [aux_sym_5701 S (aux_sym_9593 Z D) i] : aux_sym_5701 S (aux_sym_10453 ((Z.C D).ζ 3)) i := .aux_sym_9211 (T := aux_sym_9593 Z D) fun _ h => (aux_sym_703.aux_sym_8942 _ _ _ h).2
instance {z : ℂ} [aux_sym_5701 S (aux_sym_10453 z) i] : aux_sym_5701 S (aux_sym_10453 (IntermediateField.adjoin ℚ {z})) i := .aux_sym_9211 (T := aux_sym_10453 z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def AuxNs242 : Prop := aux_sym_2678 .top (aux_sym_326 1) aux_sym_10453 (aux_sym_2926 fun h : aux_sym_9078.aux_sym_6091.auxDef_2625 => h)
instance {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} [x : aux_sym_5701 S (aux_sym_10453 H) i] : aux_sym_5701 S (aux_sym_10453 H.L) i := x
section
variable {s : AuxStruct242} [x : aux_sym_5701 S (aux_sym_10453 s) i]
instance : aux_sym_5701 S (aux_sym_10453 s.s) i := x
instance : aux_sym_5701 S (aux_sym_10453 s.H) i := .aux_sym_9211 (T := aux_sym_10453 s) fun _ h => show aux_sym_270 s.H.L _ from s.hH.2.1 ▸ h
instance : aux_sym_5701 S (aux_sym_10453 s.l) i := .aux_sym_9211 (T := aux_sym_10453 s) fun _ h => (aux_sym_5566.aux_le_lem_36 s.hH.1).trans h.1
end
section
variable {s : AuxNs6498.AuxNs38} [x : aux_sym_5701 S (aux_sym_10453 s) i]
instance : aux_sym_5701 S (aux_sym_10453 s.N) i := .aux_sym_9211 (T := aux_sym_10453 s) fun _ h => h.1
instance : aux_sym_5701 S (aux_sym_10453 s.L) i := x
instance : aux_sym_5701 S (aux_sym_10453 s.m) i := .aux_sym_9211 (T := aux_sym_10453 s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : AuxStruct54} {C : D.AuxNs171} {g : AuxStruct292 D C} [aux_sym_5701 S (aux_sym_10453 g) i]
instance : aux_sym_5701 S (aux_sym_10453 g.toAuxStruct242) i := .aux_sym_9211 (T := aux_sym_10453 g) fun _ h => h.1
instance : aux_sym_5701 S (aux_sym_10453 g.N₀) i := .aux_sym_9211 (T := aux_sym_10453 g) fun _ h => h.2.2.2.1
instance : aux_sym_5701 S (aux_sym_10453 g.r) i := .aux_sym_9211 (T := aux_sym_10453 g.N₀) fun _ h => (Nat.le_of_dvd g.aux_sym_7617.2.1 ((dvd_mul_left _ _).trans g.aux_sym_7617.2.2.1)).trans h
instance : aux_sym_5701 S (aux_sym_10453 g.H₀) i := .aux_sym_9211 (T := aux_sym_10453 g) fun _ h => h.2.1
instance : aux_sym_5701 S (aux_sym_10453 g.l₀) i := .aux_sym_9211 (T := aux_sym_10453 g.H₀) fun _ h => (aux_sym_5566.aux_le_lem_36 g.aux_sym_8571.1).trans h.1
instance : aux_sym_5701 S (aux_sym_10453 g.P₀) i := .aux_sym_9211 (T := aux_sym_10453 g) fun _ h => h.2.2.1
theorem aux_lem_27917 {a} (m : a ∈ g.𝒢) : aux_sym_5701 S (aux_sym_10453 a) i := .aux_sym_9211 (T := aux_sym_10453 g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end aux_sym_4729.AuxNs5718
