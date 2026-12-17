import Proofs.Matrix.MatrixSubgroupComplexEq8

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.AuxNs1125
open aux_sym_6671 aux_sym_6671.AuxStruct54
variable {F G : ℕ → ℕ} {D : AuxStruct54} {R B j k : ℕ} {κ : Type}

theorem aux_eq_lem_6411 (F : ℕ → ℕ) (j : ℕ) : aux_sym_8270 F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem aux_sym_2349 (g : AuxStruct114 F) (h : j ≤ k) : F^[j] ≤ F^[k] := aux_lem_14776 g h
theorem aux_le_lem_7882 (g : AuxStruct114 F) (h : 0 < k) : F ≤ F^[k] := aux_lem_14776 g (j := 1) h
theorem aux_lem_31616 (g : AuxStruct114 F) (h : auxDef_12687 F) (p : 0 < k) : auxDef_12687 F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact aux_lem_16582 g h k
theorem of_complex_lem_490 (g : AuxStruct114 F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (aux_sym_10656 g _))
theorem aux_lem_14560 (g : AuxStruct114 F) (h : AuxNs1643 F^[j] D (F R)) : AuxNs1643 F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (aux_lem_32283 m (aux_sym_10656 g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, of_complex_lem_490 g c.sz.2.2⟩, c.aux_sym_4243, c.sep⟩
theorem aux_le_lem_115 (g : AuxStruct114 F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((aux_sym_4865 b).trans ((aux_le_lem_6523 (by norm_num) b).trans (g.le b))))

theorem aux_lem_23435 (g : AuxStruct114 F) (en : auxDef_5586 F) (sr : auxDef_5516 F) (aux_sym_521 : auxDef_14081 F) (sp : AuxNs1962 F) (de : AuxNs6432 F) (aux_sym_3555 : auxDef_12687 F)
    (H : ∀ G, AuxStruct114 G → (AuxNs1962 G → auxDef_3520 G) ∧ (auxDef_12687 G → auxDef_6276 G) ∧ auxDef_13684 G ∧ auxDef_1957 G ∧ auxDef_13555 G) (a : ℕ) (e : F^[a] = aux_sym_8270 F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : auxDef_12427 F^[k] := by
  have s1 : ∀ D R, aux_sym_2788 D R → W.auxDef_194 D → aux_sym_2117 F^[a * 99 + 1] D R ∧ AuxNs1643 F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(aux_sym_521 D R s t).mono (aux_le_lem_7882 g (by omega)) le_rfl, aux_lem_14560 g ?_⟩
    have s' := aux_sym_9924 s (aux_sym_10656 g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩
    · exact (sr D _ s' t c).mono (aux_le_lem_7882 g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (aux_sym_521 D' _ a1 a2) aux_sym_6135
      rw [← e] at em
      have := (H _ (aux_lem_27188 g p)).2.1 (aux_lem_31616 g aux_sym_3555 p) D D' ι _ s' a1 t a2 a3 aux_sym_6438 em
      rwa [aux_eq_lem_6411] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (H _ (aux_lem_27188 g pb)).2.2.1 (de.mono (aux_le_lem_7882 g pb)) (aux_lem_31616 g aux_sym_3555 pb) s1 D R s
  rw [aux_eq_lem_6411] at aux_sym_1323 aux_sym_1492
  have aux_sym_4257 := (H _ (aux_lem_27188 g (by omega : 0 < b * 99))).2.2.2.1 D R aux_sym_1323 aux_sym_1492
  rw [aux_eq_lem_6411] at aux_sym_4257
  have aux_sym_9620 := (H _ (aux_lem_27188 g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (aux_sym_1323.mono (aux_sym_2349 g (by omega)) le_rfl) aux_sym_4257
  rw [aux_eq_lem_6411, aux_eq_lem_6411] at aux_sym_9620
  exact ⟨aux_sym_1323.mono (aux_sym_2349 g (by omega)) le_rfl, aux_sym_9620.mono (aux_sym_2349 g h) le_rfl fun _ _ _ _ u => u⟩

theorem aux_lem_11717 (F : ℕ → ℕ) : auxDef_13364 F := fun g en sr aux_sym_521 sp de aux_sym_3555 H => by
  rw [aux_lem_14892]
  exact aux_lem_23435 g en sr aux_sym_521 sp de aux_sym_3555 H 99 rfl (by norm_num) (by norm_num)

theorem aux_sym_4960 (g : AuxStruct114 F) (s : aux_sym_2788 D R) (h : AuxNs346 F D (aux_sym_8252 D) R) :
    ∃ Y : aux_sym_9860 D, aux_sym_10453 F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have aux_sym_7269 : 65536 ≤ R := s.1
  have l := aux_sym_10656 g R
  obtain ⟨aux_sym_9490, aux_sym_1252, h_step_31012, -, aux_sym_5404, aux_sym_10146, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : aux_sym_3583 D.n ℝ → Fin r → ℂ), (M = 3 → w = aux_sym_9490) ∧ (0 < M → 3 ∣ M → aux_sym_9490 ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ aux_sym_8252 D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨aux_sym_9490, aux_sym_1252, h_step_31012, fun _ => rfl, fun _ _ => ⟨dvd_rfl, aux_sym_5404.trans (g.mono l'), aux_sym_10146, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M aux_sym_9490 ⟨m.1, m.2, le_max_right _ _⟩ aux_sym_10146.1.2.1
        ((Nat.le_add_right _ _).trans (aux_sym_5404.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨aux_sym_9490, aux_sym_1252, h_step_31012, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η aux_sym_5336 aux_sym_5555 using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(aux_sym_5336 3 rfl).symm ▸ (aux_sym_5555 M a b).1, (aux_sym_5555 M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (aux_sym_5555 M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (aux_sym_10656 g B))
  obtain ⟨-, x, -, z⟩ := aux_sym_5555 M m.1 m.2.1
  exact ⟨x.trans (g.mono u), of_complex_lem_490 (j := 1) g (z.mono le_rfl u)⟩

theorem aux_decl_336 (g : AuxStruct114 F) (cn : aux_sym_2962.auxDef_12067) (ch : aux_sym_2962.auxDef_8715) (al : auxDef_12427 F) (H : ∀ G, AuxStruct114 G → auxDef_5290 G ∧ auxDef_11640 G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : AuxStruct54) : ∃ C : D.AuxNs171, ∀ R M, aux_sym_2788 D R → AuxNs34 M R → AuxStruct196 C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ aux_sym_2962.AuxStruct50 M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, aux_sym_2788 D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have aux_sym_6281 : ∀ R, aux_sym_2788 D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s aux_sym_6281
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, aux_sym_10448, sc⟩ := aux_sym_4960 g s hs
  rw [e] at aux_sym_10448
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have aux_sym_4629 := (H _ (aux_lem_27188 g p)).1 D R₀ (q.mono (aux_le_lem_7882 g p) le_rfl) (hs.mono (aux_le_lem_7882 g p) le_rfl fun _ _ _ _ u => u) K Y aux_sym_10448
  rw [aux_eq_lem_6411, aux_eq_lem_6411] at aux_sym_4629
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, aux_sym_10146⟩ := (H _ (aux_lem_27188 g p')).2 D R₀ (q.mono (aux_le_lem_7882 g p') le_rfl) K Y aux_sym_4629
  rw [aux_eq_lem_6411] at aux_sym_10146
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := aux_sym_10448 R (aux_sym_6281 R t) M m
  obtain ⟨z, o⟩ := aux_sym_10146 R (aux_sym_6281 R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := aux_lem_14776 g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, aux_lem_7231 z (aux_lem_14776 g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem aux_lem_15931 (g : AuxStruct114 F) (cn : aux_sym_2962.auxDef_12067) (ch : aux_sym_2962.auxDef_8715) (al : auxDef_12427 F) (de : AuxNs6432 F) (aux_sym_4565 : AuxNs845 F)
    (H : ∀ G, AuxStruct114 G → auxDef_1701 G ∧ auxDef_10560 G ∧ complexDef_138 G ∧ auxDef_5290 G ∧ auxDef_11640 G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = aux_sym_8270 F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : auxDef_11663 F^[k] := by
  choose C hC using aux_decl_336 g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de aux_sym_4565 fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have aux_sym_4045 := (H _ (aux_lem_27188 g pb)).2.2.1 ld (H _ (aux_lem_27188 g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := aux_lem_14776 g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact aux_le_lem_115 g _
  have := aux_sym_4045 D D' α z M' _ (aux_sym_9924 s l) (aux_sym_9924 s' l) (aux_lem_32283 m' l) (aux_sym_4876 sα l) (aux_lem_30636 sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (aux_le_lem_7882 g pb) l) (aux_lem_32283 m l) (by omega) bs bs' (v.mono (aux_sym_2349 g p) l) (v'.mono (aux_sym_2349 g p) l)
  rw [aux_eq_lem_6411, ← Function.iterate_add_apply] at this
  exact aux_lem_31347 this (aux_lem_14776 g h' R)

theorem aux_lem_27367 (F : ℕ → ℕ) : auxDef_6071 F := fun g cn ch al de aux_sym_4565 H => by
  rw [aux_lem_14892]
  exact aux_lem_15931 g cn ch al de aux_sym_4565 H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end aux_sym_4729.aux_sym_6445.AuxNs1125
