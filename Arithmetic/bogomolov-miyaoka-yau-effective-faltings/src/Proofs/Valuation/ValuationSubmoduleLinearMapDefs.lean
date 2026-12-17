import Proofs.IntermediateField.IntermediateFieldValuationDerivation37
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

structure AuxNs210 : Prop where
  aux_sym_6199 : AuxStruct41
  loc : AuxNs3464
  laurent : aux_sym_141.aux_decl_304
  gauge : AuxNs6143.AuxStruct2
  fld_1108 : AuxNs2339.algHomDef_117
  fld_448 : AuxNs2339.auxDef_13465
  aux_sym_9069 : AuxNs2339.finsetDef_174
  fld_2421 : AuxNs2339.finsetDef_368
  fld_1100 : AuxNs2339.auxDef_10011
  fld_1148 : AuxNs2339.auxDef_2427
  aux_sym_8959 : AuxNs2339.auxDef_7138
  drop : AuxNs2339.AuxNs319
  rings : AuxNs36.AuxNs934
  one : AuxNs36.submoduleDef_69
  deg : AuxNs36.sumDef_97
  mul : AuxNs36.auxDef_1881
  aux_sym_10060 : AuxNs36.auxDef_5557
  aux_sym_2895 : AuxNs36.auxDef_13281
  val : Val.AuxNs263

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def aux_decl_65 (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ aux_sym_5384 X n b q ≤ 1}

def auxDef_5613 : Set F := {φ | ∃ a ∈ aux_decl_65 X b 7, ∃ a' ∈ aux_decl_65 X b 7, φ = a * X.D a' - a' * X.D a}

def aux_decl_144 (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

def auxDef_5431 (β : S.aux_sym_10325) (a : F) : Prop := ∃ a₁ ∈ M.AuxStruct4 β, ∃ a₂ ∈ M.AuxStruct4 β, a = M.par β * a₁ + M.par (S.aux_sym_2786 β) * a₂

def aux_decl_441 (n : ℕ) (β : S.aux_sym_10325) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def aux_sym_6479 (β : S.aux_sym_10325) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.aux_sym_61 y = if β ∈ S.aux_decl_114 then 1 else 0

def AuxNs6656 (S : AuxNs5357 L) (E : Finset S.aux_sym_10325) : Prop := E ⊆ S.aux_sym_1207 ∧ ∀ β ∈ S.aux_sym_1207, β ∈ E ↔ S.aux_sym_3399 β ∉ E

structure AuxNs2322 (T : Set S.ι) (l : ℝ) : Prop where
  fld_1738 : S.AuxStruct234 T
  two : ∀ i ∈ T, S.val i = 2
  aux_sym_1933 : S.auxDef_162
  alt : ∀ γ ∈ S.aux_decl_114, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.aux_decl_114, ∀ γ' ∈ S.aux_decl_114, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.aux_sym_2786 γ).1 ∈ T ↔ (S.aux_sym_2786 γ').1 ∉ T)
  len : ∀ γ ∈ S.aux_sym_1207, if (S.aux_sym_2786 γ).1 ∈ T then l < M.aux_sym_272 γ else M.aux_sym_272 γ = l

structure AuxNs6547 (E : Finset S.aux_sym_10325) (μ : Ω) : Prop where
  aux_sym_1380 : S.auxDef_3918
  aux_sym_8482 : AuxNs6656 S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.aux_sym_272 (S.aux_sym_3399 β) = aux_sym_6360 (b μ) ∧ aux_sym_6360 (b μ) < M.aux_sym_272 β

structure AuxStruct207 (E : Finset S.aux_sym_10325) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ aux_decl_65 X b k ∧ t ∈ aux_decl_65 X b k ∧ s ≠ 0
  node : ∀ β ∈ S.aux_decl_114, auxDef_5431 M β (s * M.gen X β ^ k) ∧ auxDef_5431 M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.aux_sym_61 (aux_decl_441 X M k β s) = 1 ∧ β.2.aux_decl_218 2 (aux_decl_441 X M k β t)
  short : ∀ β ∈ S.aux_sym_1207, β ∉ E → β.2.aux_sym_61 (aux_decl_441 X M k β s) = 1 ∧ β.2.aux_sym_61 (aux_decl_441 X M k β t) = 1
  smooth : ∀ β ∉ S.aux_decl_114, 0 < S.d β.1 → β.2.val (aux_decl_441 X M k β s) ≠ 0 ∨ β.2.val (aux_decl_441 X M k β t) ≠ 0

def AuxNs6072 (β : S.aux_sym_10325) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.AuxStruct4 β, ∃ v ∈ M.AuxStruct4 β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem iff_of_finset_lem_3 (P : Finset S.aux_sym_10325) (η : F) :
    η ∈ auxDef_10379 X b M P ↔ η ∈ aux_decl_65 X b 2 ∧ ∀ β ∈ P, auxDef_5431 M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section AuxNs5297

variable {b} {A B : Set F}

theorem aux_eq_lem_9179 (A : Set F) : aux_sym_113 (aux_decl_53 b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem aux_mem_lem_519 {a : F} (h : a ∈ A) : a ∈ aux_sym_113 (aux_decl_53 b) A := by
  rw [aux_eq_lem_9179]; exact Submodule.subset_span h

theorem aux_sym_6338 : (0 : F) ∈ aux_sym_113 (aux_decl_53 b) A := by
  rw [aux_eq_lem_9179]; exact Submodule.zero_mem _

theorem aux_sym_10549 {a a' : F} (h : a ∈ aux_sym_113 (aux_decl_53 b) A) (h' : a' ∈ aux_sym_113 (aux_decl_53 b) A) : a + a' ∈ aux_sym_113 (aux_decl_53 b) A := by
  rw [aux_eq_lem_9179] at *; exact Submodule.add_mem _ h h'

theorem aux_sym_9718 {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ aux_sym_113 (aux_decl_53 b) A) : c • a ∈ aux_sym_113 (aux_decl_53 b) A := by
  rw [aux_eq_lem_9179] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem sum_of_finset_lem_10 {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ aux_sym_113 (aux_decl_53 b) A) :
    ∑ i ∈ s, a i ∈ aux_sym_113 (aux_decl_53 b) A := by
  rw [aux_eq_lem_9179] at *; exact Submodule.sum_mem _ h

theorem aux_lem_31439 (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (aux_sym_1264 : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ aux_sym_113 (aux_decl_53 b) A) : p a := by
  rw [aux_eq_lem_9179] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact aux_sym_1264 x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem aux_lem_1107 (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ aux_sym_113 (aux_decl_53 b) B) {a : F} (h : a ∈ aux_sym_113 (aux_decl_53 b) A) :
    f a ∈ aux_sym_113 (aux_decl_53 b) B :=
  aux_lem_31439 (fun a => f a ∈ aux_sym_113 (aux_decl_53 b) B) (by simpa using aux_sym_6338) hf
    (fun _ _ h h' => by simpa using aux_sym_10549 h h') (fun _ _ hc h => by simpa using aux_sym_9718 hc h) h

theorem aux_subset_lem_163 (hAB : A ⊆ aux_sym_113 (aux_decl_53 b) B) : aux_sym_113 (aux_decl_53 b) A ⊆ aux_sym_113 (aux_decl_53 b) B := fun _ h => aux_lem_1107 .id hAB h

end AuxNs5297

end aux_sym_5167.AuxNs6225.Loc
