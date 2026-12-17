import Proofs.ZMod.ZmodPrimeFinset3

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_lem_3665 {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : aux_sym_5167.AuxNs4792 ι V, a.AuxNs149 k → a.AuxNs149 k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, h_step_22505, h0, hγ⟩ => ⟨hω, h_step_22505, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem aux_eq_lem_2401 {α : Type} (x y : aux_sym_7815 α) : aux_decl_877 (x ⊓ y) = aux_decl_877 x + aux_decl_877 y := rfl

private theorem sum_eq_lem_429 {α : Type} (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    aux_decl_877 (aux_sym_7815.listDef_3 x₀ l) = (l.map aux_decl_877).sum + aux_decl_877 x₀ := by
  induction l with
  | nil => simp [aux_sym_7815.listDef_3]
  | cons y l ih =>
    change aux_decl_877 y + aux_decl_877 (aux_sym_7815.listDef_3 x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem sum_eq_of_list_lem_9 {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem aux_lem_10638 : auxDef_10803 := by
  intro T hT k' hk r hr
  have h_step_53081 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : aux_decl_877 (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have h_step_42528 : (r.K T.o).AuxNs366 (AuxNs4792.AuxNs149 T.k) := hK.mono fun _ ha => ha.1
  rw [AuxNs441.K, aux_sym_7815.aux_lem_4021] at h_step_42528
  obtain ⟨⟨-, -, h_step_29846, hγ⟩, h_step_17281⟩ := h_step_42528
  have h_step_25701 := hsize
  rw [AuxNs441.K, sum_eq_lem_429] at h_step_25701
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (aux_lem_3665 hk), hK.mono fun a ha => aux_lem_3665 hk a ha.1, hsize, h_step_29846,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ aux_sym_7815.atom (AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))).map aux_decl_877)
      (by simp [AuxNs4096.AuxNs5507.aux_le_lem_5951])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : aux_sym_5167.AuxNs5604 T.ι T.V =>
      f.P ⊓ aux_sym_7815.atom (AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, h_step_38015⟩ := h_step_17281 _ hmem
    have h_step_87 := List.le_sum_of_mem (List.mem_map_of_mem (f := aux_decl_877) hmem)
    rw [aux_eq_lem_2401] at h_step_87
    exact ⟨(hg f hf).2, by linarith, hP.mono (aux_lem_3665 hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_step_53081⟩⟩

theorem aux_lem_3616 : auxDef_7276 := by
  intro hW h_step_11312 h_step_51856 hR hQ T s m h
  have aux_sym_3246 : ∀ x ∈ listDef_38 T s, x.AuxNs366 (AuxNs1992.AuxNs331 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (auxDef_2052 T s true r.S).AuxNs366 (AuxNs1992.AuxNs331 T m) :=
      (h_step_51856 T s m h r.z r.T r.θ (h.fld_151.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (h_step_11312 T s m h _ (h.fld_151.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (h_step_11312 T s m h _ ((hR T h.fld_151 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.fld_151 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (h_step_51856 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have aux_sym_10764 : ∀ b x, aux_decl_877 (auxDef_2052 T s b x) ≤ c * aux_decl_877 x := hW T s m h
  have h_step_12292 : ∀ b a, aux_decl_877 (auxDef_2052 T s b (.atom a)) ≤ c := fun b a => by
    simpa [aux_decl_877] using aux_sym_10764 b (.atom a)
  have h_step_25190 : ((listDef_38 T s).map aux_decl_877).sum ≤ 35 * m ^ 3 := calc
    ((listDef_38 T s).map aux_decl_877).sum ≤ (T.rules.map fun r => c * 3 * aux_decl_877 (r.K T.o)).sum := by
      rw [listDef_38, sum_eq_of_list_lem_9]
      refine List.sum_le_sum fun r hr => ?_
      have hS : aux_decl_877 (auxDef_2052 T s true r.S) ≤ c := h_step_12292 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, aux_eq_lem_2401, sum_eq_of_list_lem_9]
      calc _ ≤ c + (c + c * aux_decl_877 (r.K T.o) + (r.pl.map
          fun f => 2 * c * (aux_decl_877 f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (aux_sym_10764 _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, aux_eq_lem_2401, aux_eq_lem_2401]
            have := aux_sym_10764 false f.P
            have := h_step_12292 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (AuxNs4096.AuxNs5507.aux_le_lem_5951 f.P)
            linarith
        _ = c * 3 * aux_decl_877 (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.fld_151 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.fld_151.size.trans h.aux_sym_5500)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨aux_sym_3246 x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans h_step_25190⟩,
    h_step_25190, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ listDef_38 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end aux_sym_4781.AuxNs2484
