import Proofs.WittVector.WittNumberFieldMvpoly72

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
variable [AuxNs32]

namespace AuxNs1878

section lists

theorem sum_eq_of_list_lem_21 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_eq_of_list_lem_20 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem finset_sum_eq_lem_84 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_eq_of_list_lem_20, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section aux_sym_7162
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → AuxNs265 p}

theorem aux_le_lem_4919 (h1 : AuxNs5972) (x x' : aux_sym_7815 (AuxNs4792 ι V)) : 0 ≤ auxDef_13695 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem aux_eq_zero_lem_1159 (h1 : AuxNs5972) {x x' : aux_sym_7815 (AuxNs4792 ι V)}
    (h : submoduleDef_144 p dep N y x' ≤ submoduleDef_144 p dep N y x) :
    auxDef_13695 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem aux_le_lem_8699 (h1 : AuxNs5972) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)) :
    auxDef_13695 p dep N y x x'' ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem aux_le_lem_7388 (h1 : AuxNs5972) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)) :
    auxDef_13695 p dep N y x (x' ⊓ x'') ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem le_of_finset_lem_67 (hloc : AuxNs4403) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submoduleDef_144 p dep N y (.atom (.t v T θ)) ≤ submoduleDef_144 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleComapDef dep _ (y v) (aux_sym_5845 T) (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype ≤
    (submoduleComapDef dep _ (y w) (aux_sym_5845 T') (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem le_of_list_lem_10 {x₀ b : aux_sym_7815 (AuxNs4792 ι V)} {l : List (aux_sym_7815 (AuxNs4792 ι V))} (hb : b ∈ l) :
    submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ l) ≤ submoduleDef_144 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submoduleDef_144 p dep N y a ⊓ submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ t) ≤ submoduleDef_144 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end aux_sym_7162

theorem sum_le_lem_289 {ι V : Type} {len : aux_sym_7815 (AuxNs4792 ι V) → aux_sym_7815 (AuxNs4792 ι V) → ℝ} {r : AuxNs441 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_eq_of_list_lem_21 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem aux_le_lem_7780 (hn : 0 < n) (l : aux_sym_6157 ι κ φ s) : aux_sym_2524 ι κ φ n s l ≤ n := by
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u <;> simp [aux_sym_2524]; omega

theorem finset_mem_lem_26 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : aux_sym_6157 ι κ φ s) ∈ (aux_sym_6772 κ i : Finset (aux_sym_6157 ι κ φ s)) := by
  simp [aux_sym_6772]

theorem finset_subset_lem_3 {i j : Fin s} (h : j ≤ i) : (aux_sym_6772 κ j : Finset (aux_sym_6157 ι κ φ s)) ⊆ aux_sym_6772 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u <;> simp [aux_sym_6772] at hl ⊢
  exact hl.trans h

theorem finset_subset_lem_10 (i : Fin s) : (aux_sym_7994 κ : Finset (aux_sym_6157 ι κ φ s)) ⊆ aux_sym_6772 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u <;> simp [aux_sym_6772, aux_sym_7994] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem eq_of_mvpoly_lem_55 {z : ι → AuxNs265 p} {ρ : κ → MvPolynomial ι (AuxNs265 p)} {pl : ℕ → ι}
    {v w : aux_sym_10993 ι s (aux_sym_1120 ι n s k)} {l : aux_sym_6157 ι κ Unit s}
    (h : aux_sym_7958 (s := s) (k := k) n z ρ pl v l = aux_sym_7958 (s := s) (k := k) n z ρ pl w l) :
    mvpolyDef_76 (s := s) (k := k) n z ρ pl v l = mvpolyDef_76 (s := s) (k := k) n z ρ pl w l := by
  simp only [mvpolyDef_76, aux_sym_3628.aux_decl_111, h]

theorem of_mvpoly_finset_lem_2 (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : aux_sym_6157 ι κ Unit s) (hl : l ∈ (aux_sym_6772 κ j : Finset (aux_sym_6157 ι κ Unit s))) :
    aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [aux_sym_6772] at hl; simp [aux_sym_7958, hl, hl.trans h])

theorem of_mvpoly_finset_lem_7 (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : aux_sym_6157 ι κ Unit s) (hl : l ∈ (aux_sym_7994 κ : Finset (aux_sym_6157 ι κ Unit s))) :
    aux_sym_7958 (s := s) (k := k) n z ρ pl (.inl ()) l =
        aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [aux_sym_7994] at hl <;> rfl

def aux_sym_9135 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i : Fin s) :
    aux_sym_6157 ι κ Unit s → MvPolynomial (Fin d) (AuxNs265 p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_of_mvpoly_lem_16 {d : ℕ} (e : ι ≃ Fin d) (z : ι → AuxNs265 p)
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (l : aux_sym_6157 ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : AuxNs265 p)) (aux_sym_9135 e ρ pl i l) =
      aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [aux_sym_9135, aux_sym_7958] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_of_mvpoly_lem_15 {d : ℕ} (e : ι ≃ Fin d) {z : ι → AuxNs265 p}
    {ρ : κ → MvPolynomial ι (AuxNs265 p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : aux_sym_6157 ι κ Unit s) :
    eval (fun a => z (e.symm a)) (aux_sym_9135 e ρ pl i l) =
      aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [aux_sym_9135, aux_sym_7958] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem le_of_mvpoly_lem_103 (hloc : AuxNs4403) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
        (aux_sym_5747 (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
          (aux_sym_10233 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  le_of_finset_lem_67 hloc (finset_subset_lem_10 i) (fun l hl => eq_of_mvpoly_lem_55 (of_mvpoly_finset_lem_7 z ρ pl i l hl))

theorem le_of_mvpoly_lem_122 (hloc : AuxNs4403) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
        (aux_sym_10233 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
          (aux_sym_10233 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  le_of_finset_lem_67 hloc (finset_subset_lem_3 h) (fun l hl => eq_of_mvpoly_lem_55 (of_mvpoly_finset_lem_2 z ρ pl h l hl))

theorem le_of_mvpoly_eval_lem_2 (h_step_26873 : mvpolyPrimeFinsetDef AuxNs32.aux_sym_7090) (hL : AuxNs6177 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → AuxNs265 p} {ρ : κ → MvPolynomial ι (AuxNs265 p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : AuxNs32.sz k < p) {N : ℝ}
    (hN : (AuxNs32.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
        (aux_decl_973 (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
          (aux_sym_10233 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < AuxNs32.sz k := by exact_mod_cast
                                           (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  have h_step_7190 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_step_27836 : AuxNs32.aux_sym_7090 (Fintype.card ι) n (aux_sym_3479 k s) < p := lt_trans hL.aux_sym_7090 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((aux_sym_3479 k s : ℕ) : ℝ) * (auxDef_12410 k s * N) := by
    have h0 : (k : ℝ) / auxDef_12410 k s ≤ aux_sym_3479 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have aux_sym_8921 : ∀ l, (aux_sym_9135 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [aux_sym_9135, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [aux_sym_9135, totalDegree_X]; exact hk
    · simp only [aux_sym_9135]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [aux_sym_9135]
  intro q hq
  change (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p)
    (mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl i))) (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_12410 k s * N)
  have hQ : (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) ∈ submoduleDef_45 p (aux_sym_2524 ι κ Unit n s)
      (aux_sym_1256.aux_sym_7932 p) 1 N :=
    aux_sym_6919.2 fun a ha => (aux_iff_lem_1151.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ AuxNs32.aux_sym_7090 (Fintype.card ι) n (aux_sym_3479 k s)) →
      (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_3628.aux_decl_111 (fun l => n - aux_sym_2524 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : AuxNs265 p)) (aux_sym_9135 e ρ pl i l))
        (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_12410 k s * N + auxDef_12410 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (aux_sym_389 ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (aux_sym_1120 ι n s k + 1) := auxDef_12959 g₀
    have hg : ∀ a, ((ω a : ℤ) : AuxNs265 p) = ((g (e.symm a) : ℕ) : AuxNs265 p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have aux_sym_398 : (fun l => eval (fun a => ((ω a : ℤ) : AuxNs265 p)) (aux_sym_9135 e ρ pl i l)) =
        aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_of_mvpoly_lem_16 e z ρ pl i g l
    rw [aux_sym_398]
    unfold aux_decl_973 at hq
    have hmem := le_of_list_lem_10 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (N := N)
      (y := mvpolyDef_76 (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p)
      (mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (aux_sym_5845 (aux_sym_6772 κ i))
          (2 * auxDef_12410 k s * N) at hmem
    rwa [show 2 * auxDef_12410 k s * N = auxDef_12410 k s * N + auxDef_12410 k s * N by ring] at hmem
  have key := h_step_26873 (Fintype.card ι) n (aux_sym_3479 k s) p h_step_27836 (aux_sym_6157 ι κ Unit s) (aux_sym_2524 ι κ Unit n s)
    (aux_sym_9135 e ρ pl i) k (aux_sym_6772 κ i) N (auxDef_12410 k s * N) (auxDef_12410 k s * N) q (aux_le_lem_7780 hn) aux_sym_8921
    (mul_pos hθ h_step_7190) hM hQ hgr (fun a => z (e.symm a))
  have h_step_16598 : (fun l => eval (fun a => z (e.symm a)) (aux_sym_9135 e ρ pl i l)) =
      aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_of_mvpoly_lem_15 e pl i fun c => (hρ c).2)
  rw [h_step_16598] at key
  exact key

end main

section aux_sym_3465

def auxDef_666 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * aux_sym_2158 k)

def auxDef_4534 (k s : ℕ) : ℝ := 1 / ((AuxNs32.sz k : ℝ) * (aux_sym_6769 k s 1 * aux_sym_2158 k))

theorem aux_lt_lem_870 {k : ℕ} (hk : 1 ≤ k) : 0 < aux_sym_2158 k := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_2158
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos aux_sym_6142 2))

theorem aux_le_lem_8638 {k : ℕ} (hk : 1 ≤ k) : aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ aux_sym_6640
  rw [div_le_one (by linarith)]
  unfold aux_sym_2158
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem aux_lt_lem_606 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < aux_sym_6769 k s j := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_6769
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold aux_sym_5202
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) aux_sym_6142))
  · exact pow_pos (div_pos (aux_lt_lem_870 hk) (pow_pos aux_sym_6142 2)) _

theorem aux_le_lem_2523 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : aux_sym_6769 k s 1 ≤ aux_sym_6769 k s j := by
  unfold aux_sym_6769
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold aux_sym_5202; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (aux_lt_lem_870 hk).le (sq_nonneg _)) (aux_le_lem_8638 hk) (by omega)

end aux_sym_3465

end AuxNs1878

open AuxNs1878 in
theorem aux_lem_19029 : AuxNs1878 := by
  intro h1 hloc h_step_26873 ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN aux_sym_4271 aux_sym_4142 aux_sym_3898 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := aux_lt_lem_870 hk
  have hc1 : 0 < aux_sym_6769 k s 1 := aux_lt_lem_606 hk one_ne_zero
  have h_step_12408 : (0 : ℝ) < AuxNs32.sz k := by exact_mod_cast
                                                     (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  have hA : 0 ≤ auxDef_666 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ auxDef_4534 k s := (one_div_pos.2 (mul_pos h_step_12408 (mul_pos hc1 he))).le
  set Y := mvpolyDef_76 (s := s) (k := k) n z ρ pl
  have h_step_25700 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact aux_sym_4142 i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n ⟨j, h⟩) (aux_sym_1660 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact aux_le_lem_4919 h1 _ _
    · exact le_rfl
  have h_step_13787 : ∀ i : Fin s, auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_sym_5747 κ n) = 0 :=
    fun i => aux_eq_zero_lem_1159 h1 (le_of_mvpoly_lem_103 hloc z ρ pl N i)
  have aux_sym_10652 : ∀ i j : Fin s, j ≤ i → auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_sym_10233 κ n j) = 0 :=
    fun i j h => aux_eq_zero_lem_1159 h1 (le_of_mvpoly_lem_122 hloc z ρ pl N h)
  have h_step_50900 : ∀ i : Fin s, auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_decl_973 κ n i) = 0 :=
    fun i => aux_eq_zero_lem_1159 h1 (le_of_mvpoly_eval_lem_2 h_step_26873 hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (auxDef_7199 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (h_step_13787 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [auxDef_7199]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (aux_le_lem_7388 h1 _ _ _).trans ?_
      have h2' := aux_le_lem_8699 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (N := N) (y := Y) h1
          (aux_sym_10233 κ n i)
        (aux_sym_10233 κ n ⟨j, hjs⟩) (aux_sym_1660 κ n x ⟨j, hjs⟩)
      rw [aux_sym_10652 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have aux_sym_5024 : ∀ i : Fin s, r i ≤ auxDef_666 k * ∑ j ∈ Finset.range i, r j + auxDef_4534 k s := by
    intro i
    rw [hrj i]
    have hD : auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (aux_le_lem_7388 h1 _ _ _).trans ?_
      rw [h_step_13787 i, add_zero]
      refine (aux_le_lem_7388 h1 _ _ _).trans ?_
      rw [h_step_50900 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := aux_le_lem_4919 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (N := N) (y := Y) h1 (aux_sym_10233 κ n i)
      (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
    have h_step_54353 := aux_le_lem_4919 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (N := N) (y := Y) h1 (aux_sym_10233 κ n i)
        (aux_sym_1660 κ n x i)
    have hmem : finsetDef_355 κ n x i (auxDef_7199 κ n x i) ∈ (listDef_82 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((finsetDef_355 κ n x i (auxDef_7199 κ n x i)).pl.map fun f =>
        dp (finsetDef_355 κ n x i (auxDef_7199 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) := by
      simp only [finsetDef_355, List.map_map, Function.comp_def, h_step_25700]
      exact finset_sum_eq_lem_84 _ _
    have h_step_39066 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) - auxDef_2407 k s (i + 1) (auxDef_7742 x i)) *
          auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) *
          auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) + 1 /
              (AuxNs32.sz k : ℝ) := by
      have h := sum_le_lem_289 (len := auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y)
          (o := (.inl () : aux_sym_10993 ι s (aux_sym_1120 ι n s k)))
        (dp := dp) (e := 1 / (AuxNs32.sz k : ℝ))
        (D := auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨aux_sym_1305, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨aux_sym_1305, -, rfl⟩ := List.mem_map.1 hf
          exact aux_eq_zero_lem_1159 h1 (le_of_finset_lem_67 hloc
              (Finset.singleton_subset_iff.2 (finset_mem_lem_26 i i aux_sym_1305))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have h_step_17497 := aux_sym_3898.2.2 i
    have hc : aux_sym_6769 k s 1 ≤ aux_sym_6769 k s (i + 1) := aux_le_lem_2523 hk (by omega)
    have hcpos : 0 < aux_sym_6769 k s (i + 1) := aux_lt_lem_606 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)
    set X := auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i)
    set D := auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N Y (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
    set aux_sym_10453 := ∑ j ∈ Finset.range i, r j
    set c := aux_sym_6769 k s (i + 1)
    have h3 : c * aux_sym_2158 k * X ≤ c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 + 1 / (AuxNs32.sz k : ℝ) := by
      have h4 : c * aux_sym_2158 k * X ≤ (S0 - auxDef_2407 k s (i + 1) (auxDef_7742 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [aux_sym_3898.2.1 i]) h_step_54353
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 :=
          mul_le_mul h_step_17497 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * aux_sym_2158 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * aux_sym_2158 k * (auxDef_666 k * aux_sym_10453 + auxDef_4534 k s) =
        c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 + c / ((AuxNs32.sz k : ℝ) * aux_sym_6769 k s 1) := by
      have aux_sym_7719 : aux_sym_2158 k ≠ 0 := he.ne'
      have h_step_43986 : aux_sym_6769 k s 1 ≠ 0 := hc1.ne'
      have hR' : (AuxNs32.sz k : ℝ) ≠ 0 := h_step_12408.ne'
      unfold auxDef_666 auxDef_4534
      field_simp
    have e2 : 1 / (AuxNs32.sz k : ℝ) ≤ c / ((AuxNs32.sz k : ℝ) * aux_sym_6769 k s 1) := by
      rw [div_le_div_iff₀ h_step_12408 (mul_pos h_step_12408 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_step_39632 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + auxDef_4534 k s ≤
      (auxDef_666 k + 2) ^ j * auxDef_4534 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ auxDef_666 k * ∑ j' ∈ Finset.range j, r j' + auxDef_4534 k s := aux_sym_5024 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ auxDef_666 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := aux_sym_5024 i
  have aux_sym_10106 := h_step_39632 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (by linarith : (0 : ℝ) ≤ auxDef_666 k + 2)
  have h_step_16523 : aux_sym_8628 k s i / (AuxNs32.sz k : ℝ) = (auxDef_666 k + 2) ^ ((i : ℕ) + 1) * auxDef_4534 k s := by
    unfold aux_sym_8628 auxDef_666 auxDef_4534
    rw [mul_one_div, div_div]
    ring
  rw [h_step_16523, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
