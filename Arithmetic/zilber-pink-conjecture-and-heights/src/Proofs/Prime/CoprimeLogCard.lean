import Proofs.MvPolynomial.MvpolySubmoduleRingHom2
import Proofs.Finset.LogFinsetCard3

namespace aux_sym_5167.aux_sym_6479
open E
def auxDef_10039 (b n k : ℕ) : ℕ := AuxNs258.aux_sym_4564 n (2 * k * aux_sym_5792.aux_decl_712 b n (20 * k ^ 4))
def auxDef_11267 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def aux_sym_3224 (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (auxDef_11267 a s n k) + 1) * auxDef_11267 a s n k
def auxDef_13421 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def auxDef_10945 : ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_13421 (aux_sym_3224 auxDef_10039)

def auxDef_1745 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ auxDef_1745 j
def aux_decl_356 (j : ℕ) : ℕ := 600 * j
def aux_sym_303 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def auxDef_2848 (j : ℕ) : ℕ := 10 * aux_sym_303 j * (2 * auxDef_1745 j + 5)
def auxDef_9395 (j : ℕ) : ℕ := 2 * auxDef_2848 j + 77 * aux_sym_303 j
def size (j : ℕ) : ℕ := auxDef_5837 (aux_decl_356 j) (auxDef_9395 j) (aux_sym_9444.aux_decl_936 2 (depth j) (auxDef_9395 j))
def aux_sym_8016 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * aux_decl_356 j + 5) 2 (depth j + 1) (size j) + 2
end aux_sym_5167.aux_sym_6479

noncomputable section
namespace aux_sym_5167.aux_sym_6479
open E aux_sym_4249

def cardDef_107 (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : AuxNs4834) (b : ℕ), T.AuxNs406 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → primeDef_102 T (F b T.n T.k) (F b T.n T.k)
def cardDef_135 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def auxDef_12365 : Prop := AuxNs258.finsetDef_199 → cardDef_107 auxDef_10039
def auxDef_789 : Prop := aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927 → ∀ F, cardDef_107 F → cardDef_135 mvpolyPrimeLogDef_3 (aux_sym_3224 F)
def auxDef_3064 : Prop := ∀ F, cardDef_135 mvpolyPrimeLogDef_3 F → cardDef_135 AuxStruct12 (auxDef_13421 F)

def logDef_51 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  AuxNs2379.AuxNs1240 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def auxDef_13270 : Prop := ∀ j : ℕ, 2 ≤ j → AuxNs4035 j (aux_decl_356 j) (depth j) (auxDef_2848 j) (auxDef_9395 j) ∧ 1000 ≤ aux_sym_303 j ∧
  3 * aux_decl_356 j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def auxDef_10852 : Prop := logDef_51 → auxDef_13270 → auxDef_12009 → auxDef_6854 →
  ∀ B, cardDef_135 AuxStruct12 B → ∀ j, 2 ≤ j → coprimeLogDef_4 j (aux_sym_8016 B j)
def auxDef_11104 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def AuxNs6786 : Prop := ∀ j : ℕ, 2 ≤ j → aux_sym_8016 auxDef_10945 j ≤ aux_sym_4157.aux_sym_8097 2 (36 * j + 107)
def AuxNs1088 : Prop := auxDef_11104 → AuxNs6786
def auxDef_8597 : Prop := ∀ n B x : ℕ, B ≤ aux_sym_4157.aux_sym_8097 2 x → coprimeLogDef_4 (n + 2) B →
  aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (x + 1) : ℕ)
def coprimeLogDef_5 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def auxDef_13257 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ aux_sym_4157.aux_sym_8097 2 (A * j + C), coprimeLogDef_4 j B) →
  coprimeLogDef_5 A (A + C + 1 : ℕ)

section
variable (span : aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927) (elim : aux_sym_9444.AuxNs5078)
  (aux : AuxNs2379.AuxNs3761) (level : AuxNs258.finsetDef_199) (aux_sym_7546 : auxDef_12365) (loc : auxDef_789)
  (aux_sym_5556 : auxDef_3064) (aux_sym_7415 : logDef_51) (par : auxDef_13270) (cert : AuxNs2236) (aux_sym_4763 : mvpolyPrimeDef_29)
  (auxDef_13258 : ringHomAlgHomPrimeDef_3) (aux_sym_6382 : primeDef_23) (aux_sym_734 : auxDef_9407) (first : AuxNs1623)
  (second : auxDef_3984) (sort : logSumProdDef) (aux_sym_4420 : auxDef_12640) (triple : auxDef_3617) (h_step_12456 : auxDef_300)
  (aux_sym_6549 : auxDef_10852)
include span elim aux level aux_sym_7546 loc aux_sym_5556 aux_sym_7415 par cert aux_sym_4763 auxDef_13258 aux_sym_6382 aux_sym_734 first second sort aux_sym_4420 triple h_step_12456 aux_sym_6549

theorem aux_lem_28952 (j : ℕ) (hj : 2 ≤ j) : coprimeLogDef_4 j (aux_sym_8016 auxDef_10945 j) :=
  aux_sym_6549 aux_sym_7415 par (cert aux elim) (h_step_12456 aux_sym_4420 (triple sort) (second aux_sym_4763 (first aux_sym_4763 (aux_sym_734 auxDef_13258 aux_sym_6382)))) _
    (aux_sym_5556 _ (loc span _ (aux_sym_7546 level))) j hj
end

theorem aux_lem_2897 (aux_sym_6549 : ∀ j, 2 ≤ j → coprimeLogDef_4 j (aux_sym_8016 auxDef_10945 j)) (aux_sym_8097 : AuxNs6786) (nat : auxDef_8597)
    (n : ℕ) : aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (aux_sym_8097 _ (by omega)) (aux_sym_6549 _ (by omega))

theorem aux_lem_16802 (aux_sym_6549 : ∀ j, 2 ≤ j → coprimeLogDef_4 j (aux_sym_8016 auxDef_10945 j)) (aux_sym_8097 : AuxNs6786)
    (h : auxDef_13257) : coprimeLogDef_5 (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, aux_sym_8097 j hj, aux_sym_6549 j hj⟩

end aux_sym_5167.aux_sym_6479
