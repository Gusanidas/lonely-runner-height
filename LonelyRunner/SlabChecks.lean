module

public import LonelyRunner.SlabGrid

@[expose] public section

namespace LonelyRunner

private def chunkGridOK (c : ℕ) := (List.range 32).all (fun n => gridValueOK (32*c+n))
private def chunkPairsOK (c : ℕ) := (List.range 32).all (fun n =>
  let i := 32*c+n
  (List.range (lastSlabIndex i+1-firstSlabIndex i)).all (fun d => slabPairOK i (firstSlabIndex i+d)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk0 : chunkGridOK 0=true ∧ chunkPairsOK 0=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk1 : chunkGridOK 1=true ∧ chunkPairsOK 1=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk2 : chunkGridOK 2=true ∧ chunkPairsOK 2=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk3 : chunkGridOK 3=true ∧ chunkPairsOK 3=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk4 : chunkGridOK 4=true ∧ chunkPairsOK 4=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk5 : chunkGridOK 5=true ∧ chunkPairsOK 5=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk6 : chunkGridOK 6=true ∧ chunkPairsOK 6=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk7 : chunkGridOK 7=true ∧ chunkPairsOK 7=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk8 : chunkGridOK 8=true ∧ chunkPairsOK 8=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk9 : chunkGridOK 9=true ∧ chunkPairsOK 9=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk10 : chunkGridOK 10=true ∧ chunkPairsOK 10=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk11 : chunkGridOK 11=true ∧ chunkPairsOK 11=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk12 : chunkGridOK 12=true ∧ chunkPairsOK 12=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk13 : chunkGridOK 13=true ∧ chunkPairsOK 13=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk14 : chunkGridOK 14=true ∧ chunkPairsOK 14=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk15 : chunkGridOK 15=true ∧ chunkPairsOK 15=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk16 : chunkGridOK 16=true ∧ chunkPairsOK 16=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk17 : chunkGridOK 17=true ∧ chunkPairsOK 17=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk18 : chunkGridOK 18=true ∧ chunkPairsOK 18=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk19 : chunkGridOK 19=true ∧ chunkPairsOK 19=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk20 : chunkGridOK 20=true ∧ chunkPairsOK 20=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk21 : chunkGridOK 21=true ∧ chunkPairsOK 21=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk22 : chunkGridOK 22=true ∧ chunkPairsOK 22=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk23 : chunkGridOK 23=true ∧ chunkPairsOK 23=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk24 : chunkGridOK 24=true ∧ chunkPairsOK 24=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk25 : chunkGridOK 25=true ∧ chunkPairsOK 25=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk26 : chunkGridOK 26=true ∧ chunkPairsOK 26=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk27 : chunkGridOK 27=true ∧ chunkPairsOK 27=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk28 : chunkGridOK 28=true ∧ chunkPairsOK 28=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk29 : chunkGridOK 29=true ∧ chunkPairsOK 29=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk30 : chunkGridOK 30=true ∧ chunkPairsOK 30=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk31 : chunkGridOK 31=true ∧ chunkPairsOK 31=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk32 : chunkGridOK 32=true ∧ chunkPairsOK 32=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk33 : chunkGridOK 33=true ∧ chunkPairsOK 33=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk34 : chunkGridOK 34=true ∧ chunkPairsOK 34=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk35 : chunkGridOK 35=true ∧ chunkPairsOK 35=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk36 : chunkGridOK 36=true ∧ chunkPairsOK 36=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk37 : chunkGridOK 37=true ∧ chunkPairsOK 37=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk38 : chunkGridOK 38=true ∧ chunkPairsOK 38=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk39 : chunkGridOK 39=true ∧ chunkPairsOK 39=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk40 : chunkGridOK 40=true ∧ chunkPairsOK 40=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk41 : chunkGridOK 41=true ∧ chunkPairsOK 41=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk42 : chunkGridOK 42=true ∧ chunkPairsOK 42=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk43 : chunkGridOK 43=true ∧ chunkPairsOK 43=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk44 : chunkGridOK 44=true ∧ chunkPairsOK 44=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk45 : chunkGridOK 45=true ∧ chunkPairsOK 45=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk46 : chunkGridOK 46=true ∧ chunkPairsOK 46=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk47 : chunkGridOK 47=true ∧ chunkPairsOK 47=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk48 : chunkGridOK 48=true ∧ chunkPairsOK 48=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk49 : chunkGridOK 49=true ∧ chunkPairsOK 49=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk50 : chunkGridOK 50=true ∧ chunkPairsOK 50=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk51 : chunkGridOK 51=true ∧ chunkPairsOK 51=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk52 : chunkGridOK 52=true ∧ chunkPairsOK 52=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk53 : chunkGridOK 53=true ∧ chunkPairsOK 53=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk54 : chunkGridOK 54=true ∧ chunkPairsOK 54=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk55 : chunkGridOK 55=true ∧ chunkPairsOK 55=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk56 : chunkGridOK 56=true ∧ chunkPairsOK 56=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk57 : chunkGridOK 57=true ∧ chunkPairsOK 57=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk58 : chunkGridOK 58=true ∧ chunkPairsOK 58=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk59 : chunkGridOK 59=true ∧ chunkPairsOK 59=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk60 : chunkGridOK 60=true ∧ chunkPairsOK 60=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk61 : chunkGridOK 61=true ∧ chunkPairsOK 61=true := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk62 : chunkGridOK 62=true ∧ chunkPairsOK 62=true := by constructor <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem chunks (i : Fin 63) : chunkGridOK i.val=true ∧ chunkPairsOK i.val=true := by
  fin_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
  · exact chunk40
  · exact chunk41
  · exact chunk42
  · exact chunk43
  · exact chunk44
  · exact chunk45
  · exact chunk46
  · exact chunk47
  · exact chunk48
  · exact chunk49
  · exact chunk50
  · exact chunk51
  · exact chunk52
  · exact chunk53
  · exact chunk54
  · exact chunk55
  · exact chunk56
  · exact chunk57
  · exact chunk58
  · exact chunk59
  · exact chunk60
  · exact chunk61
  · exact chunk62

theorem slabSplitIndex {i : ℕ} (hi : i<2016) :
    gridValueOK i=true ∧ ∀ k ≤ i, i+k ≤ 2016 → i*(i-(k+1)) ≤ 56000 → slabPairOK i k=true := by
  let c : Fin 63 := ⟨i/32,by omega⟩
  let n := i%32
  have hn : n ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 32*c.val+n=i := Nat.div_add_mod i 32
  have H := chunks c
  have h1 := List.all_eq_true.mp H.1 n hn
  have h2 := List.all_eq_true.mp H.2 n hn
  change gridValueOK (32*c.val+n)=true at h1
  change (List.range (lastSlabIndex (32*c.val+n)+1-firstSlabIndex (32*c.val+n))).all _=true at h2
  rw [he] at h1 h2
  refine ⟨h1,?_⟩
  intro k hk hh ha
  obtain ⟨hl,hu⟩ := slab_candidates hk hh ha
  have H := List.all_eq_true.mp h2 (k-firstSlabIndex i) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using H

end LonelyRunner
