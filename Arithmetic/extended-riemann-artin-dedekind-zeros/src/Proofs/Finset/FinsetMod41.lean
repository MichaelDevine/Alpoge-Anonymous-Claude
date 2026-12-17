module

public import Proofs.Galois.GaloisNumberFieldMatrix14

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs3796

open aux_sym_4249 aux_sym_4249.aux_sym_1256

open Classical in
def finsetDef_58 (D : Finset aux_sym_247) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem of_finset_lem_304 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem aux_eq_lem_8578 {D : Finset aux_sym_247} {c k m : ℕ} (h : (k, m) ∈ D) : finsetDef_58 D c k m = Nat.pair c m := by
  simp [finsetDef_58, h]

theorem eq_of_finset_lem_257 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    finsetDef_58 D c k (Nat.pair c m) = m := by
  simp [finsetDef_58, of_finset_lem_304 hc k m, h]

theorem eq_of_finset_lem_346 {D : Finset aux_sym_247} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : finsetDef_58 D c k m = m := by
  unfold finsetDef_58
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem of_finset_lem_90 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (finsetDef_58 D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [aux_eq_lem_8578 hm, eq_of_finset_lem_257 hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', eq_of_finset_lem_257 hc h2.2, aux_eq_lem_8578 h2.2]
    · rw [eq_of_finset_lem_346 hm h2, eq_of_finset_lem_346 hm h2]

def finsetDef_42 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (of_finset_lem_90 hc k)

theorem eq_of_finset_lem_159 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : aux_sym_247) :
    auxDef_1269 (finsetDef_42 hc) (auxDef_1269 (finsetDef_42 hc) n) = n := by
  simp only [auxDef_1269, finsetDef_42, Function.Involutive.coe_toPerm]
  rw [of_finset_lem_90 hc n.1 n.2]
  rfl

theorem eq_of_finset_lem_112 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : aux_sym_247} (hn : n ∈ D) :
    auxDef_1269 (finsetDef_42 hc) n = aux_sym_247.aux_sym_240 c n := by
  simp only [auxDef_1269, finsetDef_42, Function.Involutive.coe_toPerm, aux_sym_247.aux_sym_240]
  rw [aux_eq_lem_8578 (show (n.1, n.2) ∈ D from hn)]

theorem eq_of_finset_lem_376 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (auxDef_1269 (finsetDef_42 hc)) = D.image (aux_sym_247.aux_sym_240 c) :=
  Finset.image_congr fun _ hn => eq_of_finset_lem_112 hc hn

theorem eq_of_finset_lem_218 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : aux_sym_247} (hn : n ∉ D)
    (hn' : n ∉ D.image (aux_sym_247.aux_sym_240 c)) : auxDef_1269 (finsetDef_42 hc) n = n := by
  simp only [auxDef_1269, finsetDef_42, Function.Involutive.coe_toPerm]
  rw [eq_of_finset_lem_346 (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [aux_sym_247.aux_sym_240]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem eq_of_finset_lem_322 {D : Finset aux_sym_247} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : aux_sym_247) :
    AuxClass.size (auxDef_1269 (finsetDef_42 hc) n) = AuxClass.size n := rfl

theorem exists_of_finset_lem_4 (D : Finset aux_sym_247) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : aux_sym_4202 aux_sym_247, AuxNs4454 σ D (D.image (aux_sym_247.aux_sym_240 c)) := by
  let e : Equiv.Perm aux_sym_247 := Function.Involutive.toPerm _ (eq_of_finset_lem_159 hc)
  obtain ⟨g, h_step_2469, hg, -⟩ := finset_eq_lem_144 e (fun n => eq_of_finset_lem_322 hc n)
    (D ∪ D.image (aux_sym_247.aux_sym_240 c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact eq_of_finset_lem_218 hc hn.1 hn.2)
  have h_step_31969 : g = auxDef_4104 (finsetDef_42 hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := eq_of_finset_lem_159 hc n
    rw [hee] at key
    rw [key]
    simp only [auxDef_4104, Equiv.coe_fn_mk, finsetDef_42]
    rfl
  refine ⟨⟨g, ⟨_, h_step_2469⟩⟩, finsetDef_42 hc, h_step_31969, eq_of_finset_lem_159 hc, eq_of_finset_lem_376 hc, ?_⟩
  intro n hn hn'
  exact eq_of_finset_lem_218 hc hn hn'

end aux_sym_10207.AuxNs1824.AuxNs3796
