import Proofs.Valuation.ValuationDerivationSumLt

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_sym_348.aux_le_lem_8242 {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h :=
  not_lt.1 fun c => absurd H (not_le.2 (aux_sym_348.aux_lt_lem_159 S d c))

theorem of_valuation_lem_9 {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = aux_sym_4 w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem eq_of_valuation_lem_271 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = aux_sym_4 w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem aux_eq_lem_10426 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : aux_sym_348 2 K F D) (hm : ¬ AuxNs3684 u S) {i : Fin 4}
    (hi : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (d : S.Dir) : S.w d (u i) = aux_sym_4 (S.w d) u := by
  refine of_valuation_lem_9.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.aux_sym_6643 (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.aux_sym_6643 (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact of_valuation_lem_9.1 hi j
  have h1 : S.aux_sym_6643 (algebraMap K F c) ≤ 1 := by
    simpa using S.aux_sym_6643.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [aux_sym_2097 (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.aux_sym_4058] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using aux_sym_348.aux_lt_lem_159 S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem AuxNs2334.aux_sym_8187 {u : Fin 4 → F} {B : Set F} (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (s : aux_sym_9970 D u)
    (hB : aux_sym_363 u ⊆ B) : ∃ x, AuxNs3684 u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := eq_of_valuation_lem_271 (C.S C.root).aux_sym_6643 u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.aux_sym_10485 (fun x => (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u) (fun e e' he hx => of_valuation_lem_9.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D _ u j))
      (List.mem_append_left _ (mem_of_derivation_lem D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact aux_sym_348.aux_le_lem_8242 _ _ (this.1 (of_valuation_lem_9.1 (aux_eq_lem_10426 s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (of_valuation_lem_9.1 (aux_eq_lem_10426 s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.aux_sym_8187
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem AuxNs2334.aux_sym_148 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (aux_sym_1207 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ aux_sym_9748 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.aux_sym_3986 x → P ⟨x, d⟩ → k ∣ aux_sym_9748 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (aux_sym_1207 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : aux_sym_9748 ((C.S y).w d' g) = -aux_sym_9748 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => aux_sym_9748 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.aux_sym_3986 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end aux_sym_5167.aux_sym_6426
